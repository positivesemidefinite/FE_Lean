module
public import FE.ProgramFits
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A single family of methods independent of the adversary's running
time, with the selected small-program parameters on every polynomial
range. Small indices use the finite compiler for correctness. -/
noncomputable section
namespace CompactFE.Dynamic
open ThreeXors.Paper Target Complexity Cryptography Filter Topology Shared
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 4200000
variable {κ c₀ a₀ z p u : ℕ} {sel : Bool} {ρ : ℝ}
variable {I Y : Type} {run : I → Str p → Y}

def Method.Built (M : Method κ c₀ run) (u a : ℕ) :=
  match M with
  | .direct _ => False
  | .expanded E => ∃ F, Realizes E F u a

def Method.PrintSize (M : Method κ c₀ run) (O : Obf κ c₀ a₀) (a : ℕ) :=
  match M with
  | .direct _ => True
  | .expanded E => E.PerItem O (2*a)

namespace Construction
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)

def Range (P : ∀ {p : ℕ} {I Y : Type} {run : I → Str p → Y}, Method κ c₀ run → ℕ → Prop) :=
  ∀ c : ℕ, ∀ᶠ l : ℕ in atTop, ∀ n ≤ (l+2)^c,
    let i := (l,n)
    P (D.sender i) (a u i) ∧
    ∀ f, querySize f ≤ (l+2)^c → P (D.reader i f) (a u i)

structure Built : Prop where
  samplers : D.Samplers
  scales : D.Scales
  compiled : D.Range (fun M => M.Built u)

def Compiles (κ c₀ u a : ℕ) :=
  ∀ {p : ℕ} {I Y : Type} {run : I → Str p → Y} (F : Program run),
    0 < p → p ≤ 2*a → F.n + querySize F.f ≤ 2^a →
    ∃ E : Extension κ c₀ run, Realizes E F u a

theorem select_method [Bits Y] [AddCommGroup Y] [LinearBits Y] (s : Setting κ c₀)
    (F : Program run) (x u : ℕ) (h : 0 < p) (e : p ≤ 2*x) :
    ∃ M : Method κ c₀ run, M.scale (Nat.clog 2 (6*(2*x))) (2*x) ∧
      (Compiles κ c₀ u x → F.n + querySize F.f ≤ 2^x → M.Built u x) := by
  by_cases ok : Compiles κ c₀ u x ∧ F.n + querySize F.f ≤ 2^x
  · obtain ⟨E,hE⟩ := ok.1 F h e ok.2
    exact ⟨.expanded E,hE.fail,fun _ _ => ⟨F,hE⟩⟩
  · obtain ⟨J,H,L⟩ := finiteJob s (Nat.clog 2 (6*(2*x))) h run
    exact ⟨.direct J,⟨H,L.le.trans e⟩,fun a b => (ok ⟨a,b⟩).elim⟩

theorem large_a (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) :
    Tendsto (fun i => a u (i,0)) atTop atTop := by
  apply tendsto_atTop.2
  intro t
  filter_upwards [tag_large hr hr' hu 1,eventually_ge_atTop (2^t)] with i hi h
  rw [pow_one] at hi
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h.trans hi)

theorem instantiate (hk : 0 < κ) (c₀ : ℕ) (hr : 0 < ρ) (hr' : ρ < 1)
    (hu : 2 < (u:ℝ)*ρ) (sel : Bool) : ∃ D : Construction κ c₀ u sel, D.Built := by
  obtain ⟨s⟩ := settings_exist κ c₀
  choose F hF using sender_bound (u := u) (sel := sel)
  choose R hR using reader_bound (u := u) (sel := sel)
  have ha (i : Index) : 0 < a u i := (shortDraw u i).bits
  choose P hP using fun i => select_method s (F i) (a u i) u (ha i) (by unfold a; omega)
  choose K hK using fun i f => select_method s (R i f) (a u i) u
    (show 0 < 2*a u i by have := ha i; omega) le_rfl
  let D : Construction κ c₀ u sel := ⟨shortDraw u,longDraw u sel,P,K⟩
  refine ⟨D,⟨fun _ => rfl,fun _ => rfl⟩,⟨fun i => (hP i).1,fun i f => (hK i f).1⟩,?_⟩
  intro c
  have large : ∀ᶠ l : ℕ in atTop, Compiles κ c₀ u (a u (l,0)) :=
    (large_a hr hr' hu).eventually (Topology.compile hk c₀ u)
  filter_upwards [large,fits_all (sel := sel) hr hr' hu c] with l hl h
  intro n hn
  obtain ⟨pub,keys⟩ := h n hn
  exact ⟨(hP _).2 hl ((hF _).le.trans pub),fun f hf =>
    (hK _ f).2 hl ((hR _ _).le.trans (keys f hf))⟩

theorem local_costs (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ)
    (h : D.Built) (cost : D.Range (fun M => M.PrintSize O)) : D.LocalCosts O := by
  intro c
  filter_upwards [h.compiled c,cost c,(large_a hr hr' hu).eventually (Extension.qualified O u)]
    with l hl hm H
  intro n hn
  let i := (l,n)
  have lift {p : ℕ} {I Y : Type} {run : I → Str p → Y} (M : Method κ c₀ run)
      (j : M.Built u (a u i)) (k : M.PrintSize O (a u i)) : M.Cost O u (b u i) := by
    cases M with
    | direct => exact (show False from j).elim
    | expanded E =>
      obtain ⟨F,hF⟩ : ∃ F, Realizes E F u (a u i) := j
      exact H E (hF.printed k)
  obtain ⟨pub,key⟩ := hl n hn
  obtain ⟨ps,ks⟩ := hm n hn
  exact ⟨lift _ pub ps,fun f hf => lift _ (key f hf) (ks f hf)⟩

end Construction
end CompactFE.Dynamic
