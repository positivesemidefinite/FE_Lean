module
public import FE.PublicProgram
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Compactness is proved independently of uniform algorithms and
of the cost of the interactive tests used by the security reduction. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Shared Complexity Cryptography Filter ThreeXors.Paper
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 4200000
variable {κ c₀ a₀ z u : ℕ} {sel : Bool} {ρ : ℝ}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)

def Compact :=
  ∃ c, ∀ p : Index,
      (samples (shortDim u p) * shortDim u p * ell (shortDim u p) +
        (D.family O).width p ≤ publicLimit sel c p) ∧
      b u p + p.2 * (1+k u sel p) ≤ publicLimit sel c p ∧
      HasCirc ((D.family O).encrypt p) (publicLimit sel c p)

theorem compact_of_costed (h : D.Costed O) : D.Compact O := by
  obtain ⟨d,width⟩ := h.1.2
  obtain ⟨e,seed⟩ := h.2.2
  have grow (i : Index) : allowance sel d i ≤ allowance sel (d+e) i :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have up (i : Index) : allowance sel e i ≤ allowance sel (d+e) i :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact D.concrete_compact O h.1.1.samplers
    (fun i => (width i).trans (grow i)) (fun i => (seed i).mono (up i))

theorem compact_families (hr : 0 < ρ) (hr' : ρ < 1) (lwe : Assumption21 ρ) :
    ∃ u : ℕ, 1/ρ < ((u:ℚ):ℝ) ∧ ∃ κ > 0, ∃ c₀ a₀ z, ∃ O : Obf κ c₀ a₀,
      ObfuscationWorks κ c₀ a₀ z O ∧
      ∀ sel : Bool, (∃ D : Construction κ c₀ u sel, D.Costed O) ∧
        ∀ D : Construction κ c₀ u sel, D.Costed O →
          Correct (D.family O) ∧ D.Compact O ∧
          (∀ i, Fintype.card (Cipher u sel i) = 2^(b u i + i.2*(1+k u sel i))) ∧
          (D.ControllerCost O ρ → Secure (D.family O)) ∧
          (D.Machines O → Uniform (D.family O)) ∧
          (D.Machines O → D.ControllerCost O ρ → Satisfies (D.family O)) := by
  obtain ⟨κ,hκ,c₀,a₀,z,O,hO⟩ := provider
  obtain ⟨u,h⟩ := exists_nat_gt (2/ρ)
  have hu := (div_lt_iff₀ hr).mp h
  refine ⟨u,?_,κ,hκ,c₀,a₀,z,O,hO,fun sel =>
    ⟨with_printers hκ hO hr hr' hu sel,fun D hD => ?_⟩⟩
  · rw [Rat.cast_natCast,div_lt_iff₀ hr]; linarith
  · obtain ⟨hc,hl⟩ := D.built_correct O hr hr' hu hO hD.1.1
    have sec := D.security_from_costs O hκ hr hr' hu lwe hO hD.1.1 hD.2.1
    have mach := fun m => D.machines_uniform O hD.1 m hD.2.2
    exact ⟨hc,D.compact_of_costed O hD,hl,sec,mach,fun m c => ⟨mach m,hc,sec c⟩⟩

end CompactFE.Dynamic.Construction
