module
public import FE.OneLevel
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Composition, with bounds, adapted from the N73 tree of merges.
The original lists have single-bit pointers. -/
noncomputable section
namespace CompactFE.Modular
open Pke Finset Function LearningDnf.Identity
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
def growth (k U j : ℕ) : ℕ := U * (1 + k * (j + 1))

variable {q k U j f l : ℕ}

theorem merge_of_ref (referee : Referee q k l f U) (k_pos : 0 < k) (j_pos : 0 < j) :
    Nonempty (Merge q (V j) (V l) (V j × Fin k) (V f) (V (l * growth k U j))) := by
  obtain ⟨l', short, B, B', referee⟩ := referee
  have : Nonempty (Fin k) := ⟨⟨0, k_pos⟩⟩
  obtain ⟨M⟩ := merge_of_referee referee j
  obtain ⟨pack, unpack, inverse⟩ :=
    exists_packing (Fin l' ⊕ Fin k × Option (Fin j) × Fin (l * U) → F2) (m := l * growth k U j) (by
      simp only [Module.finrank_pi, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, growth]
      exact (Nat.add_le_add_right short _).trans_eq (by ring))
  exact ⟨M.pad .id (fun c => ⟨c, id, fun _ => rfl⟩) pack unpack inverse⟩

theorem merge_of_levels (k_pos : 0 < k) (U_pos : 0 < U) (j_pos : 0 < j) (h : ℕ)
    (referees : ∀ l', l ≤ l' → l' ≤ l * growth k U j ^ h → Referee q k l' f U) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : Nonempty B), Fintype.card A = 2 ^ (j * h) ∧
      Fintype.card B = h * (2 ^ j * k) + 1 ∧ Nonempty (Merge q A (V l) B (V f) (V (l * growth k U j ^ h))
       ) := by
  have grows : 0 < growth k U j := Nat.mul_pos U_pos (by omega)
  induction h with
  | zero =>
    rw [pow_zero, mul_one]
    exact ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, by simp, by simp, ⟨.single⟩⟩
  | succ h ih =>
    have shorter : l * growth k U j ^ h ≤ l * growth k U j ^ (h + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right grows h.le_succ)
    obtain ⟨A, B, _, _, _, pointers, blocks, ⟨below⟩⟩ := ih fun l' lo hi => referees l' lo (hi.trans shorter)
    obtain ⟨top⟩ := merge_of_ref (referees _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos grows)) shorter) k_pos j_pos
    have : Nonempty (Fin k) := ⟨⟨0, k_pos⟩⟩
    rw [pow_succ, ← mul_assoc l]
    refine ⟨V j × A, B ⊕ V j × Fin k, inferInstance, inferInstance, ⟨.inr (0, ⟨0, k_pos⟩)⟩, ?_, ?_,
      ⟨below.comp top⟩⟩
    · simp [pointers, mul_add, pow_add, mul_comm]
    · simp [blocks]; ring

/-- A tree of height h merges up to 2^(j h) pointers of f bits. -/
theorem merge_of_referees {K : ℕ} (k_pos : 0 < k) (U_pos : 0 < U) (j_pos : 0 < j) (h : ℕ) (long : 1 ≤ l)
    (few : K ≤ 2 ^ (j * h))
    (referees : ∀ l', l ≤ l' → l' ≤ l * growth k U j ^ h → Referee q k l' f U) :
    ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B), Fintype.card B = h * (2 ^ j * k) + 1 ∧
      Nonempty (Merge q (Fin K) F2 B (V f) (V (l * growth k U j ^ h))) := by
  classical
  obtain ⟨A, B, _, _, _, pointers, blocks, ⟨M⟩⟩ := merge_of_levels k_pos U_pos j_pos h referees
  obtain ⟨place⟩ : Nonempty (Fin K ↪ A) := Embedding.nonempty_of_card_le (by rwa [pointers, Fintype.card_fin])
  obtain ⟨pack, unpack, inverse⟩ := exists_packing F2 (m := l) (by simpa using long)
  refine ⟨B, inferInstance, inferInstance, blocks, ⟨M.pad (.pi fun c => pack ∘ₗ ∑ i with place i = c, .proj i)
    (fun i => ⟨place i, unpack, fun q => ?_⟩) .id id fun _ => rfl⟩⟩
  simp [inverse, sum_filter]

end CompactFE.Modular
