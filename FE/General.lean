module
public import FE.Factory
public import ThreeXors.Paper.General.Construction
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The shared-string obfuscator itself is a theorem. Security of its
two internal scales still needs the local hypotheses on pads, shallow
functions and hints. No such hypothesis enters simultaneous correctness. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target ThreeXors.Paper
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 2600000

theorem provider : ∃ κ > 0, ∃ c₀ a₀ z, ∃ O : Obf κ c₀ a₀, ObfuscationWorks κ c₀ a₀ z O := by
  obtain ⟨κ,hκ,c₀,a₀,z,h⟩ := general_construction
  exact ⟨κ,hκ,c₀,a₀,z,h.obfuscation⟩

/-- All circuit sizes and every input and output length. The existence
claim here includes correctness and the exact ciphertext space. It makes
no efficiency or privacy claim about the default compiler. -/
theorem correct_families (u : ℕ) {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ < 1)
    (hu : 2 < (u:ℝ)*ρ) :
    ∀ sel, ∃ F : Family u sel, Correct F ∧
      ∀ i, Fintype.card (Cipher u sel i) = 2^(b u i + i.2*(1+k u sel i)) := by
  obtain ⟨κ,_,c₀,a₀,z,O,hO⟩ := provider
  obtain ⟨s⟩ := settings_exist κ c₀
  intro sel
  obtain ⟨D,sc,_,_⟩ := exists_scaled s u sel
  exact ⟨D.family O,D.correct hO sc (tag_large hr hr' hu),fun _ => ciphertext_length _ _ _⟩

theorem reduction {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (lwe : Assumption21 ρ) :
    ∃ u : ℕ, 1/ρ < ((u:ℚ):ℝ) ∧ ∃ κ > 0, ∃ c₀ a₀ z, ∃ O : Obf κ c₀ a₀,
      ObfuscationWorks κ c₀ a₀ z O ∧
      ∀ sel : Bool, ∀ D : Construction κ c₀ u sel,
        D.Implementation O ρ → D.LocalSecurity O z ρ → Satisfies (D.family O) := by
  obtain ⟨κ,hκ,c₀,a₀,z,O,hO⟩ := provider
  obtain ⟨u,h⟩ := exists_nat_gt (2/ρ)
  have hu := (div_lt_iff₀ hr).mp h
  refine ⟨u,?_,κ,hκ,c₀,a₀,z,O,hO,fun _ D => D.assemble O hr hr' hu lwe hO⟩
  rw [Rat.cast_natCast,div_lt_iff₀ hr]
  linarith
end CompactFE.Dynamic.Construction
