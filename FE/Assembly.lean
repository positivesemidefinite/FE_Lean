module
public import FE.Compact
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Gathering the remaining cryptographic and computational hypotheses.
The expansion lengths, loss estimates, observer-dependent wire budgets
and the union over message lengths have all been discharged. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Shared Complexity Cryptography Filter ThreeXors.Paper
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 2600000
variable {κ c₀ a₀ z u : ℕ} {sel : Bool} {ρ : ℝ}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)

structure Machines : Prop where
  setup : Samplable (fun i => ((D.family O).code i).scheme.setup)
  issue : PPT (fun i (z : Str (k u sel i) × Query i.2) => ((D.family O).code i).scheme.keygen z.1 z.2)
  enc : Efficient (D.family O).encrypt
  dec : Efficient (fun i (z : Key i × Cipher u sel i) => ((D.family O).code i).scheme.dec z.1 z.2)

structure Implementation (ρ : ℝ) : Prop where
  scales : D.Scales
  short : ∀ i, Accurate (sp _ _) (D.short i)
  long : ∀ i, Accurate (lp _ _ _) (D.long i)
  machines : D.Machines O
  costs : ∃ d, D.PublicCost O d
  tests : ∀ c : ℕ, ∀ᶠ l : ℕ in atTop, ∀ n ≤ (l+2)^c, D.TestsCost O ρ (l,n) ((l+2)^c)

def LocalSecurity (z : ℕ) (ρ : ℝ) :=
  ∀ t c : ℕ, ∀ᶠ l : ℕ in atTop, ∀ n ≤ (l+2)^c, D.Inner O z ρ t (l,n) ((l+2)^c)

theorem resources (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ)
    (impl : D.Implementation O ρ) (inner : D.LocalSecurity O z ρ) (lwe : Assumption21 ρ) : D.Enough O ρ z := by
  obtain ⟨t,hard⟩ := eventually_atTop.1 lwe
  have loc : Method.From ρ t := fun j hj _ => hard j hj
  intro c
  obtain ⟨a,ha⟩ := impl.costs
  obtain ⟨m,hm⟩ := polyBounded_iff_le_pow.mp
    (show PolyBounded fun i => (i+(i+2)^c+2)^a by fun_prop)
  obtain ⟨d,hd,h⟩ := budgets (sel := sel) hr hr' hu c m
  refine ⟨d,?_⟩
  filter_upwards [h,impl.tests c,inner t c] with i hi ht hj
  intro n hn
  refine ⟨impl.short _,impl.long _,(ha.long _).mono ?_,hi n hn,⟨t,hj n hn,loc⟩,ht n hn⟩
  apply le_trans _ ((hm i).trans (Nat.pow_le_pow_right (by omega) hd))
  unfold allowance size
  split <;> gcongr <;> omega

theorem uniform (impl : D.Implementation O ρ) : Uniform (D.family O) := by
  obtain ⟨d,h⟩ := impl.costs
  exact ⟨impl.machines.setup,impl.machines.issue,impl.machines.enc,impl.machines.dec,D.compact O h⟩

theorem assemble (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) (lwe : Assumption21 ρ)
    (obf : ObfuscationWorks κ c₀ a₀ z O)
    (impl : D.Implementation O ρ) (inner : D.LocalSecurity O z ρ) :
    Satisfies (D.family O) :=
  D.satisfies hr hr' hu lwe obf impl.scales (D.resources O hr hr' hu impl inner lwe) (D.uniform O impl)

end CompactFE.Dynamic.Construction
