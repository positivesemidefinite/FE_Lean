module
public import FE.ClockedTests
public import FE.RequestTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Exact simulation of a fixed-pair controller. Replies may depend on the
remaining query budget and on the whole padded request. A transition
consults its reply sampler on every tick, ignoring it on other branches. -/
noncomputable section
namespace CompactFE.PairMachine
open Target Complexity Cryptography Dialogue Machine
open scoped Classical
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 24576

abbrev Memory (q w : ℕ) := Option Bool × Bool × Fin (q+1) × Str w × Str w
abbrev RepliesAt (q w : ℕ) := Fin (q+1) → Str w → Law (Str w)
abbrev Pair (n : ℕ) := Str n × Str n

variable {q n w : ℕ}
def check (v : Pair n) (r : Str w) :=
  ((request (n := n) r).map fun f => decide (Allowed queryEval f v)).getD false

def dec (a : Fin (q+1)) : Fin (q+1) := ⟨a.val-1,by omega⟩
def live (seen : Bool) (a : Fin (q+1)) (st msg : Str w) : Memory q w := (none,seen,a,st,msg)
def stop (a : Bool) (x : Memory q w) : Memory q w := (some a,x.2)

variable (step : Step n w) (v : Pair n) (ct : Str w) (R : RepliesAt q w)

def move (x : Memory q w) (ans : Str w) : Memory q w :=
  let z := step x.2.2.2
  if x.1.isSome then x
  else if z.2.1 then stop (z.2.2.1 && x.2.1) x
  else if z.2.2.1 then
    if x.2.1 = false ∧ z.2.2.2.2 = v then live true x.2.2.1 z.1 ct else stop false x
  else if check v z.2.2.2.1 then live x.2.1 (dec x.2.2.1) z.1 ans
  else stop false x

def transition (x : Memory q w) :=
  (R x.2.2.1 (step x.2.2.2).2.2.2.1).map (move step v ct x)

def scoreAt (fuel : ℕ) (x : Memory q w) : ℝ :=
  (ticks (transition step v ct R) fuel x).pr fun y => y.1 = some true

theorem succ_score (fuel : ℕ) (x : Memory q w) :
    scoreAt step v ct R (fuel+1) x = (R x.2.2.1 (step x.2.2.2).2.2.2.1).ex
      fun ans => scoreAt step v ct R fuel (move step v ct x ans) := by
  rw [scoreAt,ticks]
  rfl

theorem stop_score (fuel : ℕ) (b : Bool) (x : Memory q w) :
    scoreAt step v ct R fuel (stop b x) = if b then 1 else 0 := by
  induction fuel with
  | zero => simp [scoreAt,ticks,Law.pr_pure,stop]
  | succ fuel ih =>
    rw [succ_score]
    have same (a : Str w) : move step v ct (stop b x) a = stop b x := by simp [move,stop]
    simp only [same,Law.ex_const,ih]

variable {K C : Type} [Coded K] [Coded C]

def Matches {l : ℕ} (a : Fin (q+1)) (keys : Replies l (Query n) K) :=
  ∀ (i : Fin l) (r : Str w) (f : Query n), request r = some f →
    R ⟨a.val-i.val,by omega⟩ r = (keys i f).map (buffer w)

theorem tail {l : ℕ} {a : Fin (q+1)} {keys : Replies (l+1) (Query n) K}
    (h : Matches R a keys) : Matches R (dec a) (fun i : Fin l => keys i.succ) := by
  intro i r f hr
  have e : (⟨(dec a).val-i.val,by omega⟩ : Fin (q+1)) =
      ⟨a.val-i.succ.val,by omega⟩ := Fin.ext (by simp [dec]; omega)
  rw [e]
  exact h i.succ r f hr

theorem score_eq (c : C) (fuel : ℕ) (st msg : Str w) (seen : Bool)
    {l : ℕ} (a : Fin (q+1)) (keys : Replies l (Query n) K) (bound : fuel ≤ l)
    (h : Matches R a keys) :
    scoreAt step v (buffer w c) R fuel (live seen a st msg) =
    (compile queryEval v c (interact step fuel st msg) seen l).score keys := by
  induction fuel generalizing l st msg seen a with
  | zero => simp [scoreAt,ticks,Law.pr_pure,live,interact,compile,score]
  | succ fuel ih =>
    cases l with
    | zero => omega
    | succ l =>
      have lt : fuel ≤ l := by omega
      rw [succ_score]
      simp only [interact,move,live,Option.isSome_none,Bool.false_eq_true,if_false]
      by_cases endNow : (step (st,msg)).2.1 = true
      · simp [endNow,Law.ex_const,stop_score,compile,score]
      simp only [if_neg endNow]
      by_cases challenge : (step (st,msg)).2.2.1 = true
      · by_cases ok : seen = false ∧ (step (st,msg)).2.2.2.2 = v
        · simp only [if_pos challenge,if_pos ok,Law.ex_const,compile]
          exact ih _ _ _ a keys (by omega) h
        · simp [challenge,ok,Law.ex_const,stop_score,compile,score]
      simp only [if_neg challenge]
      cases hr : request (n := n) (step (st,msg)).2.2.2.1 with
      | none => simp [check,hr,Law.ex_const,stop_score,compile,score]
      | some f =>
        by_cases ok : Allowed queryEval f v
        · have reply : R a (step (st,msg)).2.2.2.1 = (keys 0 f).map (buffer w) := by
            simpa using h 0 _ _ hr
          simp only [check,hr,Option.map_some,Option.getD_some,decide_eq_true ok,if_true,
            compile,if_pos ok,score,reply,Law.ex_map]
          apply Law.ex_congr
          intro k
          exact ih _ _ _ _ _ lt (tail R h)
        · simp [check,hr,ok,Law.ex_const,stop_score,compile,score]

end CompactFE.PairMachine
