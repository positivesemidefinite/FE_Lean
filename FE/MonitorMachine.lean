module
public import FE.PairTests
public import FE.Observer
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The adaptive controller chooses its own challenge. Retain each
padded request in its slot until the ordered pair is known. The log
represents exactly the predicate accumulated by Dialogue.monitor. -/
noncomputable section
namespace CompactFE.MonitorMachine
open Target Complexity Cryptography Dialogue Machine PairMachine
open scoped Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 24576

abbrev History (q w : ℕ) := Fin (q+1) → Str w
abbrev State (n q w : ℕ) :=
  Option Bool × Option (Pair n) × History q w × Fin (q+1) × Str w × Str w

variable {q n w : ℕ}
def valid (h : History q w) (a : Fin (q+1)) (v : Pair n) :=
  ∀ i, a < i → check v (h i) = true

theorem write {a : Fin (q+1)} (ha : 0 < a.val) (h : History q w)
    {r : Str w} {f : Query n} (hr : request r = some f) :
    valid (Function.update h a r) (dec a) =
      fun v : Pair n => valid h a v ∧ Allowed queryEval f v := by
  funext v
  apply propext
  have hd : (dec a).val = a.val - 1 := rfl
  have E : check v r = true ↔ Allowed queryEval f v := by simp [check,hr]
  constructor
  · intro H
    constructor
    · intro i hi
      have u := H i (by omega)
      rwa [Function.update_of_ne (ne_of_gt hi)] at u
    · apply E.mp
      simpa only [Function.update_self] using H a (by omega)
  · rintro ⟨H,A⟩ i hi
    by_cases b : i = a
    · subst i; rw [Function.update_self]; exact E.mpr A
    rw [Function.update_of_ne b]
    apply H
    omega

def testOld (h : History q w) (a : Fin (q+1)) (old : Option (Pair n)) :=
  (old.map (fun v => decide (valid h a v))).getD false
def start (old : Option (Pair n)) (h : History q w) (a : Fin (q+1))
    (st msg : Str w) : State n q w := (none,old,h,a,st,msg)
def finish (b : Bool) (x : State n q w) : State n q w := (some b,x.2)

variable (step : Step n w) (reply : Pair n → Str w) (R : RepliesAt q w)

def advance (x : State n q w) (ans : Str w) : State n q w :=
  let z := step x.2.2.2.2
  let a := x.2.2.2.1
  let h := x.2.2.1
  if x.1.isSome then x
  else if z.2.1 then finish (z.2.2.1 && testOld h a x.2.1) x
  else if z.2.2.1 then
    if x.2.1.isSome then finish false x
    else start (some z.2.2.2.2) h a z.1 (reply z.2.2.2.2)
  else if (request (n := n) z.2.2.2.1).isSome then
    start x.2.1 (Function.update h a z.2.2.2.1) (dec a) z.1 ans
  else finish false x

def tick (x : State n q w) :=
  (R x.2.2.2.1 (step x.2.2.2.2).2.2.2.1).map (advance step reply x)

def probability (fuel : ℕ) (x : State n q w) : ℝ :=
  (ticks (tick step reply R) fuel x).pr fun y => y.1 = some true

theorem succ_prob (fuel : ℕ) (x : State n q w) :
    probability step reply R (fuel+1) x = (R x.2.2.2.1 (step x.2.2.2.2).2.2.2.1).ex
      fun ans => probability step reply R fuel (advance step reply x ans) := by
  rw [probability,ticks]
  rfl

theorem finished (fuel : ℕ) (b : Bool) (x : State n q w) :
    probability step reply R fuel (finish b x) = if b then 1 else 0 := by
  induction fuel with
  | zero => simp [probability,ticks,Law.pr_pure,finish]
  | succ fuel ih =>
    rw [succ_prob]
    have same (a : Str w) : advance step reply (finish b x) a = finish b x := by simp [advance,finish]
    simp only [same,Law.ex_const,ih]

variable {K C : Type} [Coded K] [Coded C]

theorem monitor_eq (cipher : Str n → C) (bit : Bool)
    (fuel : ℕ) (st msg : Str w) (old : Option (Pair n))
    {l : ℕ} (a : Fin (q+1)) (keys : Replies l (Query n) K)
    (bound : fuel ≤ l) (cnt : a.val = l) (h : History q w) (hr : Matches R a keys) :
    probability step (fun v => buffer w (cipher (side bit v))) R fuel (start old h a st msg) =
    (monitor queryEval cipher bit (interact step fuel st msg) (valid h a) old l).score keys := by
  induction fuel generalizing l st msg old a h with
  | zero => simp [probability,ticks,Law.pr_pure,start,interact,monitor,score]
  | succ fuel ih =>
    cases l with
    | zero => omega
    | succ l =>
      have lt : fuel ≤ l := by omega
      rw [succ_prob]
      simp only [interact,advance,start,Option.isSome_none,Bool.false_eq_true,if_false]
      by_cases endNow : (step (st,msg)).2.1 = true
      · cases old <;> simp [endNow,Law.ex_const,finished,monitor,score,testOld]
      simp only [if_neg endNow]
      by_cases challenge : (step (st,msg)).2.2.1 = true
      · cases old with
        | none =>
          simp only [if_pos challenge,Option.isSome_none,Bool.false_eq_true,if_false,Law.ex_const,monitor]
          exact ih _ _ _ a keys (by omega) cnt h hr
        | some v => simp [challenge,Law.ex_const,finished,monitor,score]
      simp only [if_neg challenge]
      cases he : request (n := n) (step (st,msg)).2.2.2.1 with
      | none => simp [Law.ex_const,finished,monitor,score]
      | some f =>
        have replyEq : R a (step (st,msg)).2.2.2.1 = (keys 0 f).map (buffer w) := by
          simpa using hr 0 _ _ he
        simp only [Option.isSome_some,if_true,monitor,score,replyEq,Law.ex_map]
        apply Law.ex_congr
        intro k
        rw [← write (a := a) (by omega) h he]
        exact ih _ _ _ _ _ lt (by simp [dec,cnt]) _ (tail R hr)

end CompactFE.MonitorMachine
