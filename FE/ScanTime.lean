module
public import FE.Timings
public import FE.Intervals
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A uniform Turing machine for searching one arithmetic-decoding
interval. The cursor decreases even on the exceptional inputs. -/
noncomputable section
namespace CompactFE.Machine
open Complexity Interval
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
abbrev Word := Complexity.Binary ℕ
abbrev Cursor (X : Type) := Bool × X × Word

section
variable {X : Type} [Inhabited X]
def advance (b : X → ℕ) (p : Cursor X) (x : X) : Cursor X :=
  if p.1 then p else
  if p.2.2.val < b x then (true,x,p.2.2) else (false,default,⟨p.2.2.val-b x⟩)

def release (p : Cursor X) : X × Word :=
  if p.1 then p.2 else (default,⟨0⟩)

theorem scan_fold (b : X → ℕ) (s : List X) (t : ℕ) :
    release (s.foldl (advance b) (false,default,⟨t⟩)) =
      ((scan b s t).1,⟨(scan b s t).2⟩) := by
  have stop (s : List X) (x : X) (t : Word) :
      s.foldl (advance b) (true,x,t) = (true,x,t) := by
    induction s with
    | nil => rfl
    | cons a s ih => exact ih
  induction s generalizing t with
  | nil => rfl
  | cons x s ih =>
    rw [List.foldl_cons,scan]
    by_cases h : t < b x
    · simp [advance,h,stop,release]
    · simpa only [advance,Bool.false_eq_true,if_false,if_neg h] using ih (t-b x)

theorem scan_le (b : X → ℕ) (s : List X) (t : ℕ) : (scan b s t).2 ≤ t := by
  induction s generalizing t with
  | nil => exact Nat.zero_le _
  | cons x s ih =>
    rw [scan]; split
    · exact le_rfl
    · exact (ih _).trans (Nat.sub_le ..)
end

variable {α : Type} {e : α → Complexity.Tree} {X : α → Type}
  [∀ i, Coded (X i)] [∀ i, Inhabited (X i)]
  {s : ∀ i, List (X i)} {b : ∀ i, X i → ℕ} {t : α → ℕ}
theorem scan_time (bx : Bounded e X) (h0 : PTime e (fun i => (default : X i)))
    (hs : PTime e s) (hb : BTime (ext e X) fun p => b p.1 p.2) (ht : BTime e t) :
    PTime e fun i => ((scan (b i) (s i) (t i)).1, (⟨(scan (b i) (s i) (t i)).2⟩ : Word)) := by
  let Z (i) := Cursor (X i)
  let start (i) : Z i := (false,default,⟨t i⟩)
  have hstart : PTime e start := (PTime.const false).pair (h0.pair ht)
  let I (a : α) (_ : ℕ) (v : Z a) := v.2.2.val ≤ t a
  have small : SmallIf e fun a v => ∃ j ≤ (s a).length, I a j v :=
    (SmallIf.prod (SmallIf.of_bounded (P := fun _ _ => True) (Bounded.const Bool))
      ((SmallIf.of_bounded (P := fun _ _ => True) bx).prod (SmallIf.le_binary ht))).mono
        (by rintro a v ⟨j,_,hj⟩; exact ⟨trivial,trivial,hj⟩)
  have step (a i v) (x : X a) (_ : x ∈ s a) (h : I a i v) :
      I a (i+1) (advance (b a) v x) := by
    unfold I advance
    split_ifs
    exacts [h,h,(Nat.sub_le ..).trans h]
  have move : PTime (ext (ext e Z) fun p => X p.1)
      (fun p => advance (b p.1.1) p.1.2 p.2) := by
    have H : BTime (ext (ext e Z) fun p => X p.1) (fun p => b p.1.1 p.2) :=
      PTime.pull (e' := ext (ext e Z) fun p => X p.1) hb (fun p => ⟨p.1.1,p.2⟩) (PTree.self.fst.fst.node PTree.self.snd)
    unfold advance
    polytime
  have sol := PTime.foldl_of_invariant (f := fun a => advance (b a)) I small
    (fun _ => le_rfl) step hs hstart move
  have final : PTime e fun i => release ((s i).foldl (advance (b i)) (start i)) := by
    unfold release; polytime
  exact final.congr fun i => (scan_fold (b i) (s i) (t i)).symm

end CompactFE.Machine
