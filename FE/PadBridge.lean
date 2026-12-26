module
public import FE.PadSecurity
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The exact pad premise of the split-generator lemma. The paper's
modular identity is still needed for the compressed digest. -/
noncomputable section
namespace CompactFE.Binary
open Cryptography Complexity Modular LearningDnf.ManyKeys
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {q d p r S H T b μ C cost : ℕ} [NeZero q] {ε : ℝ} {A : Type} [Fintype A]

abbrev Addr (A : Type) (T b : ℕ) := A × Blocks T b
def view (a : Fin p) (f : Str r → Vec q (p+1)) (ω : Coins q p r (Addr A T b))
    (j : A) : View p q T b := fun i e y => shown a f ω (j,y) i e

theorem random_given (a : Fin p) (i : ℕ) (hi : 1 ≤ i)
    {f : Str (coins (4^i)) → Vec (modulus (4^i)) (p+1)} (hf : bounded (4^i) f)
    (h : Indist H ε (batch (Addr A T b) (law f)) (unif _))
    (room : 2^S + price (modulus (4^i)) p (Fintype.card (Addr A T b)) ≤ H)
    (loss : ε + ε ≤ 1/(2:ℝ)^S) :
    RandomGiven S (view (A := A) (T := T) (b := b) a f)
      (fun ω j y => pad (view a f ω j) ω.1.1 y) := by
  let Ω := Coins (modulus (4^i)) p (coins (4^i)) (Addr A T b)
  let Y := A → Blocks T b → F2
  let X := A → View p (modulus (4^i)) T b
  let tab := Addr A T b → Fin p → F2 → Fin (modulus (4^i)) → F2
  let g := fun z : tab × (Addr A T b → F2) =>
    ((fun (j : A) k e y => z.1 (j,y) k e : X),(fun j y => z.2 (j,y) : Y))
  have hg : IsProj g := by unfold g; fun_prop
  have cmp := ((pads a f h room).map_proj hg).mono le_rfl loss
  have e (ω : Ω) (j : A) (y : Blocks T b) : pad (view a f ω j) ω.1.1 y = ω.2 (j,y) :=
    true_key a i hi hf ω.1.1 (ω.1.2 (j,y)).1 (ω.1.2 (j,y)).2 (ω.2 (j,y))
  unfold RandomGiven Alike
  simp only [e]
  apply (GC.indist (X := X × Y) rfl _ _).mpr
  rw [← law_equiv (Equiv.prodCongr (Equiv.refl Ω) (Equiv.curry A (Blocks T b) F2))
    (fun z : Ω × Y => (view a f z.1, z.2))]
  exact cmp

theorem split_from_decision (A : Type) [Fintype A] (a : Fin p)
    (i : ℕ) (hi : 1 ≤ i) (m : samples (4^i) = p+1)
    (I : Identity p (modulus (4^i)) T b μ C cost)
    (hard : (experiment (4^i) (by positivity)).DecisionHard H ε)
    (room : 2^(S + cost + 2 + 1) +
        price (modulus (4^i)) p (Fintype.card (Addr A T b)) +
        overhead (modulus (4^i)) p (4^i) (Fintype.card (Addr A T b)) ≤ H)
    (loss : 2 * expense (4^i) (Fintype.card (Addr A T b)) ε ≤ 1/(2:ℝ)^(S + cost + 2 + 1)) :
    Nonempty (SplitGenerator T b μ C Unit (Fin p) A S) := by
  obtain ⟨f,sec,_,hf⟩ := finite_list (Addr A T b) (by positivity) m hard room
  have hg := random_given a i hi hf sec (S := S + cost + 2 + 1) le_rfl (by rwa [← two_mul])
  let Ω := LearningDnf.Coins.of (Coins (modulus (4^i)) p (coins (4^i)) (Addr A T b))
  exact Modular.split_generator I Ω (view a f) (fun ω => ω.1.1) hg
end CompactFE.Binary
