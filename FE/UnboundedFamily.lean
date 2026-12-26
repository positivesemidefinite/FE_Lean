module
public import FE.Instantiate
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The two unbounded families. The existence and correctness of a family
with the selected parameters have no computational premises. Uniform
algorithms and costs of printing, evaluation and interaction are open. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Shared Complexity Cryptography Filter ThreeXors.Paper
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 4200000
variable {κ c₀ a₀ z u : ℕ} {sel : Bool} {ρ : ℝ}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)

structure Public (d : ℕ) : Prop where
  width : ∀ i, (D.family O).width i ≤ allowance sel d i
  seed : ∀ i, HasCirc (D.Evaluation O i) (allowance sel d i)

structure Computations (ρ : ℝ) : Prop where
  machines : D.Machines O
  published : ∃ d, D.Public O d
  printing : D.Range (fun M => M.PrintSize O)
  tests : ∀ c : ℕ, ∀ᶠ l : ℕ in atTop, ∀ n ≤ (l+2)^c, D.TestsCost O ρ (l,n) ((l+2)^c)

theorem implementation (h : D.Built) (cost : D.Computations O ρ) : D.Implementation O ρ := by
  obtain ⟨d,hp⟩ := cost.published
  refine ⟨h.scales,?_,?_,cost.machines,D.public_cost O h.samplers hp.width hp.seed,cost.tests⟩
  · intro i
    unfold Accurate
    rw [h.samplers.short]
    exact Interval.residue_good _
  · intro i
    unfold Accurate
    rw [h.samplers.long]
    exact Interval.residue_good _

theorem built_correct (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ)
    (hO : ObfuscationWorks κ c₀ a₀ z O) (h : D.Built) :
    Correct (D.family O) ∧ ∀ i, Fintype.card (Cipher u sel i) = 2^(b u i + i.2*(1+k u sel i)) :=
  ⟨D.correct hO h.scales (tag_large hr hr' hu),fun _ => ciphertext_length _ _ _⟩

theorem built_secure (hk : 0 < κ) (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ)
    (lwe : Assumption21 ρ) (hO : ObfuscationWorks κ c₀ a₀ z O) (h : D.Built)
    (cost : D.Computations O ρ) : Satisfies (D.family O) :=
  D.assemble O hr hr' hu lwe hO (D.implementation O h cost)
    (D.remove_scales hk hr hr' hu lwe
      (D.schedule_of_costs O hr hr' hu (D.local_costs O hr hr' hu h cost.printing)))

theorem unbounded (hr : 0 < ρ) (hr' : ρ < 1) (lwe : Assumption21 ρ) :
    ∃ u : ℕ, 1/ρ < ((u:ℚ):ℝ) ∧ ∃ κ > 0, ∃ c₀ a₀ z, ∃ O : Obf κ c₀ a₀,
      ObfuscationWorks κ c₀ a₀ z O ∧
      ∀ sel : Bool, (∃ D : Construction κ c₀ u sel, D.Built) ∧
        ∀ D : Construction κ c₀ u sel, D.Built →
          Correct (D.family O) ∧ (∀ i, Fintype.card (Cipher u sel i) = 2^(b u i + i.2*(1+k u sel i))) ∧
          (D.Computations O ρ → Satisfies (D.family O)) := by
  obtain ⟨κ,hκ,c₀,a₀,z,O,hO⟩ := provider
  obtain ⟨u,h⟩ := exists_nat_gt (2/ρ)
  have hu := (div_lt_iff₀ hr).mp h
  refine ⟨u,?_,κ,hκ,c₀,a₀,z,O,hO,fun sel =>
    ⟨instantiate hκ c₀ hr hr' hu sel,fun D hD => ?_⟩⟩
  · rw [Rat.cast_natCast,div_lt_iff₀ hr]
    linarith
  · obtain ⟨hc,hl⟩ := D.built_correct O hr hr' hu hO hD
    exact ⟨hc,hl,D.built_secure O hκ hr hr' hu lwe hO hD⟩

end CompactFE.Dynamic.Construction
