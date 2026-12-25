module
public import FE.HalfDegree
@[expose] public section


/-! Counting the exceptional terms in U.7. Different summands may omit
different blocks. No digest coefficient multiplies the enumerated sum. -/
noncomputable section
namespace CompactFE.Modular
open Pke LearningDnf Finset
open scoped Classical
variable {q t : ℕ} [NeZero q] {J B Y : Type} [Fintype B] [Nonempty B]

theorem enumerate [Fintype J] (g : (J → ZMod q) → F2) (w : (B → Y) → J → ZMod q)
    (blind : ∀ i, ∃ j, Ignores j (fun y => w y i)) :
    IsCylinderSum (q^Fintype.card J) (fun y => g (w y)) := by
  let I := fun (z : J → ZMod q) (i : J) (y : B → Y) =>
    if w y i = z i then (1 : F2) else 0
  have one (z : J → ZMod q) (i : J) : IsCylinderSum 1 (I z i) := by
    obtain ⟨j,hj⟩ := blind i
    apply IsCylinderSum.of_ignores (j := j)
    intro y y' e
    have eq : w y i = w y' i := hj e
    simp [I,eq]
  have term (z : J → ZMod q) := IsCylinderSum.const_mul (g z)
    (IsCylinderSum.prod univ fun i _ => one z i)
  apply ((IsCylinderSum.sum univ fun z _ => term z).mono (by simp [ZMod.card])).congr
  intro y
  rw [sum_eq_single (w y)]
  · simp [I]
  · intro z _ h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm h)
    rw [prod_eq_zero (mem_univ i) (by simp [I,hi]),mul_zero]
  · simp

def BlindSum (t : ℕ) (g : (B → Y) → ZMod q) :=
  ∃ w : (B → Y) → Fin t → ZMod q,
    (∀ i, ∃ j, Ignores j (fun y => w y i)) ∧ ∀ y, g y = ∑ i, w y i

theorem pair {g h : (B → Y) → ZMod q} (a : BlindSum t g) (b : BlindSum t h)
    (d : ZMod q → ZMod q → F2) :
    IsCylinderSum (q^(t+t)) (fun y => d (g y) (h y)) := by
  obtain ⟨u,hu,eu⟩ := a
  obtain ⟨v,hv,ev⟩ := b
  let w : (B → Y) → Fin t ⊕ Fin t → ZMod q := fun y => Sum.elim (u y) (v y)
  have blind : ∀ i, ∃ j, Ignores j (fun y => w y i) := by
    rintro (i|i)
    · exact hu i
    · exact hv i
  have e := enumerate (fun z => d (∑ i, z (.inl i)) (∑ i, z (.inr i))) w blind
  simpa [w,eu,ev] using e

end CompactFE.Modular
