module
public import FE.Bound
@[expose] public section


/-! The selective observer fixes the ordered pair before receiving pk.
The functions and the time of the challenge remain adaptive. -/
noncomputable section
namespace CompactFE
open Cryptography Complexity Dialogue
open scoped Classical
variable {X Y F K C : Type} {q : ℕ}

def Announces (v : X × X) : Play X F K C → Prop
  | .halt _ => True
  | .ask _ next => ∀ k, Announces v (next k)
  | .challenge w _ => w = v

theorem mismatch (eval : F → X → Y) {v w : X × X} (ne : w ≠ v)
    (c : C) (A : Play X F K C) (h : Announces v A) (R : Replies q F K) :
    (Dialogue.compile eval w c A false q).score R = 0 := by
  induction A generalizing q with
  | halt => simp [Dialogue.compile,score]
  | ask f next ih =>
    cases q with
    | zero => simp [Dialogue.compile,score]
    | succ q =>
      rw [Dialogue.compile]
      split_ifs
      · rw [score]
        simp only [fun k => ih k (h k) (fun a => R a.succ), Law.ex_const]
      · simp [score]
  | challenge p next =>
    change p = v at h
    subst p
    simp [Dialogue.compile,score,Ne.symm ne]

namespace Programs
variable {n a b k l Q S : ℕ} {M W T U V : Type} {η ε γ δ α β : ℝ}
variable (D : Programs n a b k l F Y M W T U V)
variable (A : Observer M U n b k l F V)
variable [Finite W] [Nonempty W]

theorem single (v : Pairing n) (sel : ∀ pk, Announces v (A pk))
    (m : M) (t : Str b) (p : Siblings b k) (u : U) (j : IDs Q l) (i : Bool) :
    (unif (Bundle n k)).ex (D.doneAt A i m t p u j) =
    Literals.actual D.P j (D.fiber A Q m u t v) D.tables (D.literalPost p t j) (side i v) := by
  rw [by_pair,Finset.sum_eq_single v]
  · intro w _ hw
    unfold Literals.actual fiber
    simp only [fun c R => mismatch D.eval hw c _ (sel (m,u)) (q := Q) R, Law.ex_const]
  · simp

variable [Bits T] [Bits U] [Bits V] [Bits W] [Bits M]
variable {sim : F → Y → Law (T × Active n k)}

theorem finite_selective (v : Pairing n) (sel : ∀ pk, Announces v (A pk))
    (sec : D.Security S η ε γ δ) (cost : ∀ i, D.Costs A i Q S)
    (priv : D.Private A S Q α β sim) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    |accept D.eval A false D.scheme.real - accept D.eval A true D.scheme.real| ≤
      2*loss a b Q η ε γ δ + 2*(n*α + Q*β) + (Q.choose 2:ℝ)/2^l := by
  have e := D.isolate A false sec (cost false) hε hδ
  have g := D.isolate A true sec (cost true) hε hδ
  rw [abs_sub_comm] at g
  have f : |D.isolated A false Q - D.isolated A true Q| ≤
      2*(n*α + Q*β) + (Q.choose 2:ℝ)/2^l := by
    apply D.average A (by positivity)
    intro m t p u j hj
    rw [single _ _ v sel,single _ _ v sel]
    exact D.compare_pair A priv hβ m t p u j hj v
  refine (abs_sub_le _ _ _).trans ((add_le_add e ((abs_sub_le _ _ _).trans (add_le_add f g))).trans ?_)
  exact le_of_eq (by ring)
end Programs
end CompactFE
