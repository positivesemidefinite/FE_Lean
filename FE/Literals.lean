module
public import FE.Dialogue
@[expose] public section


/-! Lemma 4.3. All randomness of the other programs can be put in
`post`, including freshly sampled siblings and obfuscation randomness.
The observer can make later queries depend on complete earlier answers. -/
noncomputable section
namespace CompactFE.Literals
open Cryptography Complexity Dialogue
open scoped Classical
variable {n k l Q S U : ℕ} {T F K Y : Type}
variable (P : Mask k l) (j : Fin Q → Str l)
variable (A : Active n k → Dialogue F K Q)
variable (garble : F → Law (Literal n k T))
variable (post : Fin Q → F → Literal n k T → Law K)

def actual (x : Str n) : ℝ :=
  (unif (Bundle n k)).ex fun r =>
    (A (chooseRows (outer r) x)).score fun a f =>
      (garble f).bind fun g => post a f (g.1,wrap P (j a) r g.2)

def rows (x : Str n) (v : Active n k) (p : Fin Q → Active n k) : ℝ :=
  (A v).score fun a f => (garble f).bind fun g =>
    post a f (visible P (j a) v (g.1,chooseRows g.2 x)
      (fun i => g.2 i (x i + 1) + p a i))

theorem change_coordinates (x : Str n) :
    actual P j A garble post x =
      (unif (Active n k)).ex fun v => (law (hidden P j)).ex fun p =>
        rows P j A garble post x v (transpose p) := by
  let f := fun w : Active n k × (Fin n → Str k) =>
    rows P j A garble post x w.1 (transpose (hidden P j w.2))
  refine Eq.trans ?_ ((ex_unif_equiv (split x) f).trans (ex_unif_pair f))
  apply Law.ex_congr
  intro r
  apply congrArg (A (chooseRows (outer r) x)).score
  funext a g
  apply Law.bind_congr
  intro w
  rw [split_rows r P (j a) x w.2]
  rfl

def selected (x : Str n) (f : F) : Law (T × Active n k) :=
  (garble f).map fun g => (g.1,chooseRows g.2 x)

def release (v : Active n k) (a : Fin Q) (f : F) (z : T × Active n k) : Law K :=
  (unif (Active n k)).bind fun u => post a f (visible P (j a) v z u)

theorem erase (x : Str n) (v : Active n k) :
    ((unif (Pads n k Q)).ex fun p => rows P j A garble post x v (transpose p)) =
    (A v).score (fun a f => (selected garble x f).bind (release P j post v a f)) := by
  rw [ex_unif_equiv transpose (rows P j A garble post x v)]
  unfold rows
  rw [Dialogue.presample (Z := Active n k) (A v) (fun a f u => (garble f).bind fun g =>
    post a f (visible P (j a) v (g.1,chooseRows g.2 x) (fun i => g.2 i (x i + 1) + u i)))]
  apply congrArg (A v).score
  funext a f
  rw [Law.bind_comm,selected,Law.map_bind]
  apply Law.bind_congr
  intro g
  exact congrArg (fun μ => Law.bind μ (post a f)) (erase_unused P (j a) v x g)

/-- Only the output function is supplied to the simulator. -/
def ideal (sim : F → Y → Law (T × Active n k)) (answers : F → Y) : ℝ :=
  (unif (Active n k)).ex fun v => (A v).score fun a f =>
    (sim f (answers f)).bind (release P j post v a f)

theorem privacy [Bits T] (x : Str n) (eval : F → Str n → Y)
    (sim : F → Y → Law (T × Active n k)) {ε δ : ℝ}
    (unseen : Pseudorandom (law (hidden (n := n) P j)) S ε)
    (gc : ∀ f, Indist U δ (selected garble x f) (sim f (eval f x)))
    (d0 : 0 ≤ δ)
    (test : ∀ v, Testable S (fun p => rows P j A garble post x v (transpose p)))
    (tests : ∀ v, Fits U (A v) (release P j post v) (fun _ => selected garble x)) :
    |actual P j A garble post x - ideal P j A post sim (fun f => eval f x)| ≤ ε + Q*δ := by
  rw [change_coordinates,ideal]
  apply Law.abs_ex_sub_le_const
  intro v
  refine (abs_sub_le _ _ _).trans (add_le_add ((test v).bound unseen) ?_)
  rw [erase]
  exact exchange (A v) (release P j post v) (fun _ => selected garble x)
    (fun _ f => sim f (eval f x)) d0 (tests v) (fun _ f => gc f)

end CompactFE.Literals
