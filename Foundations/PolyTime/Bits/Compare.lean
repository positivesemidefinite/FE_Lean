module
public import Foundations.PolyTime.Bits.Positions
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Digitwise comparison of binary numbers, with no requirement that their values be small. -/

noncomputable section

namespace Pke.Unif

universe u

/-- The order of two numbers is determined by the most significant digit in which they differ. -/
private theorem lt_iff_testBit {m n l : ℕ} (hm : m < 2 ^ l) (hn : n < 2 ^ l) : m < n ↔
    ∃ i < l, m.testBit i = false ∧ n.testBit i = true ∧ ∀ j < l, i < j → m.testBit j = n.testBit j := by
  induction l generalizing m n with
  | zero => simp at hm hn; simp [hm, hn]
  | succ l ih =>
    rw [pow_succ] at hm hn
    have e := ih (m := m/2) (n := n/2) (by omega) (by omega)
    constructor
    · intro lt
      by_cases h : m/2 < n/2
      · obtain ⟨i,hi,z,o,s⟩ := e.mp h
        refine ⟨i+1,by omega,by rw [Nat.testBit_succ]; exact z,
          by rw [Nat.testBit_succ]; exact o,?_⟩
        rintro (_|j) hj hg
        · omega
        simpa only [Nat.testBit_succ] using s j (by omega) (by omega)
      · refine ⟨0,by omega,Nat.mod_two_eq_zero_iff_testBit_zero.mp (by omega),
          Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega),?_⟩
        rintro (_|j) hj hg
        · omega
        rw [Nat.testBit_succ,Nat.testBit_succ,show m/2 = n/2 by omega]
    · rintro ⟨_|i,hi,z,o,s⟩
      · have eq : m/2 = n/2 := by
          apply Nat.eq_of_testBit_eq
          intro j
          by_cases h : j < l
          · simpa only [Nat.testBit_succ] using s (j+1) (by omega) (by omega)
          · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : m/2 < 2^l)
              (Nat.pow_le_pow_right two_pos (by omega : l ≤ j))),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : n/2 < 2^l)
              (Nat.pow_le_pow_right two_pos (by omega : l ≤ j)))]
        have := Nat.mod_two_eq_zero_iff_testBit_zero.mpr z
        have := Nat.mod_two_eq_one_iff_testBit_zero.mpr o
        omega
      · rw [Nat.testBit_succ] at z o
        have h : m/2 < n/2 := e.mpr ⟨i,by omega,z,o,fun j hj hg => by
          simpa only [Nat.testBit_succ] using s (j+1) (by omega) (by omega)⟩
        omega

variable {α : Type u} {e : α → Tree} {b c : α → ℕ} {x : ∀ a, Fin (b a) → F2} {y : ∀ a, Fin (c a) → F2}

theorem PTime.testBit_num {i : α → ℕ} (hx : PTime e x) (hi : PTime e i) :
    PTime e fun a => (Pke.num (x a)).testBit (i a) := by
  have := of_listed_fin hx.listed
  have digit : PTime e fun a => if h : i a < b a then Decidable.decide (x a ⟨i a, h⟩ = 1) else false := by ptime
  refine digit.congr fun a => ?_
  split_ifs with h
  · rw [← congrFun (bin_num (x a)) ⟨i a, h⟩, Pke.bin, binDigit]
    cases (Pke.num (x a)).testBit (i a) <;> rfl
  · exact Nat.testBit_lt_two_pow ((num_lt _).trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 h)))

theorem PDec.num_lt_num (hx : PTime e x) (hy : PTime e y) : PDec e fun a => num (x a) < num (y a) := by
  have := PTime.of_listed_fin hx.listed
  have := PTime.of_listed_fin hy.listed
  refine PDec.congr ?_ fun a => lt_iff_testBit (l := b a + c a)
    ((num_lt _).trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..)))
    ((num_lt _).trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..)))
  ptime [PTime.testBit_num, PDec.ballLT]

end Pke.Unif
