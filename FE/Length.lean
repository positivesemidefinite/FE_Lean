module
public import FE.UnboundedFamily
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A bound on the actual length of one publication at the selected
parameters. This concerns the bit string, including the common string. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Shared Complexity Cryptography Filter ThreeXors.Paper
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {κ c₀ a₀ z u T : ℕ} {sel : Bool} {ρ : ℝ}

def itemLength (κ c₀ a₀ T : ℕ) :=
  if h : ∃ P : ObfuscatorParameters κ c₀, Selected P T then h.choose.length a₀ else 0

theorem length_eq {P : ObfuscatorParameters κ c₀} (h : Selected P T) :
    P.length a₀ = itemLength κ c₀ a₀ T := by
  have E : ∃ P : ObfuscatorParameters κ c₀, Selected P T := ⟨P,h⟩
  rw [itemLength,dif_pos E]
  have e : P.toParameters = E.choose.toParameters := by
    apply Parameters.ext
    · exact h.1.trans E.choose_spec.1.symm
    · exact h.2.1.trans E.choose_spec.2.1.symm
    · exact h.2.2.trans E.choose_spec.2.2.symm
  rw [e]

def smallLength (κ c₀ a₀ u l : ℕ) := itemLength κ c₀ a₀ (20*(2*a u (l,0)))

theorem length_poly (κ c₀ a₀ : ℕ) (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) :
    PolyBounded (smallLength κ c₀ a₀ u) := by
  let L (l : ℕ) := Nat.clog 2 (l+2)
  have pd := dim_poly (u := u) (d := fun i => i+1) (by fun_prop) (fun _ => Nat.succ_pos _)
  have ps := seed_poly pd (fun _ => ⟨_,le_max_left _ _,rfl⟩)
  obtain ⟨g,hg⟩ := polyBounded_iff_le_pow.mp ((PolyBounded.const 20).mul ((PolyBounded.const 2).mul ps))
  have large : Tendsto (fun l => 20*(2*a u (l,0))) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [(large_a hr hr' hu).eventually (eventually_ge_atTop m)] with i hi
    change m ≤ a u (i,0) at hi
    omega
  apply (show PolyBounded (fun l => (2*(l+2))^2) by fun_prop).of_eventually_le
  filter_upwards [large.eventually (Arrays.output (κ := κ) (c₀ := c₀) a₀ (g+1))] with l h
  have Lpos : 1 ≤ L l := Nat.clog_pos (by decide) (by omega)
  have hm := hg (L l-1)
  beta_reduce at hm
  rw [Nat.sub_add_cancel Lpos] at hm
  have bound : 20*(2*a u (l,0)) ≤ (2*L l)^(g+1) :=
    hm.trans ((Nat.pow_le_pow_left (by omega : L l-1+2 ≤ 2*L l) g).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have cap : 2^(L l) ≤ 2*(l+2) := by
    have le : 2^(L l-1) < l+2 := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < l+2)
    rw [← Nat.sub_add_cancel Lpos,pow_succ]; omega
  unfold smallLength itemLength
  split
  next e =>
    obtain ⟨_,hj,hm'⟩ := e.choose_spec
    have t := (Nat.pow_le_pow_iff_left (by omega : g+1 ≠ 0)).mp ((h _ hj hm').trans bound)
    unfold Parameters.length
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) t).trans
    rw [mul_comm 2 (L l),pow_mul]
    exact Nat.pow_le_pow_left cap _
  · exact Nat.zero_le _

end CompactFE.Dynamic.Construction
