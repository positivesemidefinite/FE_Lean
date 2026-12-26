module
public import FE.Security
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Explicit bounds on every expanded stream. No maximum circuit size
occurs in the definitions of the PRG, the tapes, or the real keys. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Concrete AnyInput Complexity Cryptography Filter Shared
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1600000
variable {u : ℕ} {sel : Bool} {ρ : ℝ} {n Q k r : ℕ}

def nodes (n Q : ℕ) := n+2+(Q+(n+2)+Q)
def room (n Q k : ℕ) :=
  k+k + (n+n*(2*k)) + (1+k) +
  ((n+2)+(n+2)*(2*k)+nodes n Q*(1+2*k)) + nodes n Q*(2*2)*2*(1+k)

structure Widths (n Q k r : ℕ) : Prop where
  grow : len (Str k × Str k) ≤ r
  bundle : len (Bundle n k) ≤ r
  final : len (Lbl k) ≤ r
  tape : ∀ f : Query n, querySize f ≤ Q → len (TapeFor f k) ≤ r
  pad : ∀ f : Query n, querySize f ≤ Q →
    len (Pke.Garble.Pads k (GC.Nodes (n+2) f.1 f.2.1)) ≤ r

theorem widths (h : room n Q k ≤ r) : Widths n Q k r := by
  have two : Fintype.card F2 = 2 := ZMod.card _
  have bound (f : Query n) (hf : querySize f ≤ Q) :
      Fintype.card (GC.Nodes (n+2) f.1 f.2.1) ≤ nodes n Q := by
    simp only [GC.Nodes,Fintype.card_sum,Fintype.card_fin,nodes]
    unfold querySize at hf
    omega
  unfold room at h
  constructor
  · simp only [Str,len_prod,len_fun,Fintype.card_fin,len_F2,mul_one]
    omega
  · simp only [Bundle,Str,len_prod,len_fun,Fintype.card_fin,len_F2,mul_one,two]
    omega
  · simp only [Lbl,Str,len_prod,len_fun,Fintype.card_fin,len_F2,mul_one]
    omega
  · intro f hf
    simp only [TapeFor,Tape,GC.Randomness,Bundle,Str,Pke.Garble.Coins,Pke.V,Pke.F2,
      len_prod,len_fun,Fintype.card_fin,len_F2,mul_one,two]
    refine le_trans ?_ (show n+2+(n+2)*(2*k)+nodes n Q*(1+2*k) ≤ r by omega)
    have := bound f hf
    gcongr
  · intro f hf
    simp only [Pke.Garble.Pads,Pke.Garble.Row,Pke.Garble.Label,Pke.V,Pke.F2,
      len_prod,len_fun,Fintype.card_fin,len_F2,mul_one,Fintype.card_prod,two]
    refine le_trans ?_ (show nodes n Q*(2*2)*2*(1+k) ≤ r by omega)
    have := bound f hf
    gcongr

theorem long_poly {f : ℕ → ℕ} (h : PolyBounded f) :
    PolyBounded (fun i => longSeed (longDim u sel (i,f i))) := by
  let d := fun i => longDim u sel (i,f i)
  have hd : PolyBounded d := by
    apply dim_poly (u := u) (d := fun i => if sel then i+2 else i+f i+2)
    · cases sel <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
    · intro i
      split <;> omega
  have hs := seed_poly hd (fun i => ⟨_,le_max_left _ _,rfl⟩)
  have hm := sample_poly hd
  change PolyBounded (fun i => longSeed (d i))
  unfold longSeed
  exact ((hm.mul hd).mul (show PolyBounded (fun i => ell (d i)) by unfold ell; fun_prop)).add hs

theorem mono_room {n' k' : ℕ} (hn : n ≤ n') (hk : k ≤ k') : room n Q k ≤ room n' Q k' := by
  unfold room nodes
  gcongr

theorem grow_k {i n n' : ℕ} (hn : n ≤ n') :
    longSeed (longDim u sel (i,n)) ≤ longSeed (longDim u sel (i,n')) := by
  have hd : longDim u sel (i,n) ≤ longDim u sel (i,n') := by
    cases sel
    · simp only [longDim,dim,Bool.false_eq_true,if_false,Rat.cast_natCast,Real.rpow_natCast]
      gcongr <;> norm_num
    · exact le_rfl
  unfold longSeed shortSeed coins samples ell
  gcongr <;> omega

theorem poly_power {f : ℕ → ℕ} (h : PolyBounded f) :
    ∃ d : ℕ, ∀ᶠ i in atTop, f i ≤ (i+2)^d := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c+1,?_⟩
  filter_upwards [eventually_ge_atTop c] with i hi
  rw [pow_succ]
  have e := Nat.pow_le_pow_left (by omega : i ≤ i+2) c
  have p : 0 < (i+2)^c := by positivity
  nlinarith [hc i]

theorem streams (u c a : ℕ) (sel : Bool) :
    ∃ d : ℕ, a ≤ d ∧ ∀ᶠ i : ℕ in atTop, ∀ n ≤ (i+2)^c,
      Widths n ((i+2)^c) (longSeed (longDim u sel (i,n))) ((i+2)^d) := by
  let f := fun i : ℕ => (i+2)^c
  have hf : PolyBounded f := by unfold f; fun_prop
  have hk := long_poly (u := u) (sel := sel) hf
  obtain ⟨d,h⟩ := poly_power (show PolyBounded (fun i =>
    room (f i) (f i) (longSeed (longDim u sel (i,f i)))) by unfold room nodes; fun_prop)
  refine ⟨max a d,le_max_left _ _,?_⟩
  filter_upwards [h] with i hi
  intro n hn
  apply widths
  exact (mono_room hn (grow_k (u := u) (sel := sel) (i := i) hn)).trans
    (hi.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
end CompactFE.Dynamic.Construction
