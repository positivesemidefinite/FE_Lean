module
public import FE.ScanTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A polynomial machine for the very same recursive decoder as the
statistical estimate. Only interval size and offset are carried
from one coordinate to the next. -/
noncomputable section
namespace CompactFE.Machine
open Complexity Interval
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 380000
abbrev Position := Word × Word

section
variable {X : Type} [Inhabited X] (s : List X) (M : ℕ) (w : X → ℕ)
def cell (z : Position) : X × Word :=
  let v := scan (block M w z.1.val) s z.2.val
  (v.1,⟨v.2⟩)

def move (z : Position) : Position :=
  (⟨block M w z.1.val (cell s M w z).1⟩,(cell s M w z).2)

theorem position_le (hw : ∀ i, w i ≤ M) (z : Position) (j : ℕ) :
    let a := (move s M w)^[j] z
    a.1.val ≤ z.1.val ∧ a.2.val ≤ z.2.val := by
  induction j with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    let y := (move s M w)^[j] z
    have H (i) : block M w y.1.val i ≤ y.1.val := by
      by_cases hm : M = 0
      · simp [block,hm]
      exact (Nat.div_le_div_right (Nat.mul_le_mul_left y.1.val (hw i))).trans
        (by rw [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm)])
    exact ⟨(H (cell s M w y).1).trans ih.1,(scan_le _ _ _).trans ih.2⟩

theorem decoded (z : Position) (m : ℕ) (i : Fin m) :
    decode s M w m z.1.val z.2.val i = (cell s M w ((move s M w)^[i.val] z)).1 := by
  induction m generalizing z with
  | zero => exact i.elim0
  | succ m ih =>
    cases i using Fin.cases with
    | zero => simp [decode,cell]
    | succ i =>
      rw [Fin.val_succ,Function.iterate_succ_apply,← ih,decode,Fin.cons_succ]
      rfl
end

variable {α : Type} {e : α → Complexity.Tree} {X : α → Type}
  [∀ i, Coded (X i)] [∀ i, Inhabited (X i)] [∀ i, Finite (X i)]
  {s : ∀ i, List (X i)} {w : ∀ i, X i → ℕ} {M m : α → ℕ} {z : α → Position}
theorem cell_time (bx : Bounded e X) (h0 : PTime e (fun i => (default : X i)))
    (hs : PTime e s) (hM : BTime e M)
    (hw : PTime e (fun i x => (⟨w i x⟩ : Word))) (hz : PTime e z) :
    PTime e fun i => cell (s i) (M i) (w i) (z i) := by
  have B : BTime (ext e X) fun p => block (M p.1) (w p.1) (z p.1).1.val p.2 :=
    BTime.divNat (BTime.mulNat (PTime.weaken hz.fst) hw.unlam) (PTime.weaken hM)
  exact scan_time bx h0 hs B hz.snd

theorem move_time (bx : Bounded e X) (h0 : PTime e (fun i => (default : X i)))
    (hs : PTime e s) (hM : BTime e M)
    (hw : PTime e (fun i x => (⟨w i x⟩ : Word))) :
    PTime (ext e fun _ => Position) fun p => move (s p.1) (M p.1) (w p.1) p.2 := by
  let E := ext e fun _ => Position
  have B : BTime E (fun p => M p.1) := PTime.weaken hM
  have H := cell_time (e := E) (w := fun p => w p.1) (bx.pull _ ptree_ext) h0.weaken
      hs.weaken B hw.weaken PTime.var
  have R : BTime E (fun p => w p.1 (cell (s p.1) (M p.1) (w p.1) p.2).1) :=
    PTime.pull (e' := E) hw.unlam (fun p => ⟨p.1,_⟩) (PTree.self.fst.node H.fst)
  exact PTime.pair (BTime.divNat (BTime.mulNat
    (show BTime E (fun p => p.2.1.val) from PTree.self.snd.fst) R) B) H.snd

theorem decode_time (bx : Bounded e X) (h0 : PTime e (fun i => (default : X i)))
    (hs : PTime e s) (hM : BTime e M)
    (hw : PTime e (fun i x => (⟨w i x⟩ : Word))) (le : ∀ i x, w i x ≤ M i)
    (hz : PTime e z) (hm : PTime e m) :
    PTime e fun i => decode (s i) (M i) (w i) (m i) (z i).1.val (z i).2.val := by
  let E := ext e fun i => Fin (m i)
  have L : BTime E (fun p => (z p.1).1.val) := hz.fst.weaken
  have R : BTime E (fun p => (z p.1).2.val) := hz.snd.weaken
  have step := move_time bx h0 hs hM hw
  have J : PTime E (fun p => (move (s p.1) (M p.1) (w p.1))^[p.2.val] (z p.1)) :=
    PTime.iterate_of_invariant (e := E) (n := fun p => p.2.val) (z := fun p => z p.1) (f := fun p => move (s p.1) (M p.1) (w p.1))
      ((SmallIf.le_binary L).prod (SmallIf.le_binary R))
      (fun p j _ => position_le (s p.1) (M p.1) (w p.1) (le p.1) (z p.1) j)
      (step.pull (e' := ext E fun _ => Position) (fun p => ⟨p.1.1,p.2⟩) (PTree.self.fst.fst.node PTree.self.snd))
      (show PTime E (fun p => p.2.val) from PTree.self.snd) hz.weaken
  have C := cell_time (e := E) (M := fun p => M p.1) (w := fun p => w p.1)
    (bx.pull _ ptree_ext) h0.weaken hs.weaken (PTime.weaken hM) hw.weaken J
  exact PTime.lam (.fin hm) (C.fst.congr (fun p => decoded (s p.1) (M p.1) (w p.1) (z p.1) (m p.1) p.2))
end CompactFE.Machine
