module
public import FE.TapeBudget
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Every tape switch has a test for the actual continuation, including
the branches below responses of probability zero. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs PairMachine MonitorMachine Concrete Filter Dialogue Local
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1800000
variable {κ c₀ a₀ u : ℕ} {sel : Bool} {ρ : ℝ}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)
variable {i : Index} {Q W S : ℕ} {step : Step i.2 W} {bit : Bool}
    {g : Branches u sel i} {V : Bundle i.2 (k u sel i)} {t : Str (b u i)} {J : IDs Q i.1}

abbrev tapePred (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀) (i : Index) (S Q : ℕ) :=
  ((D.core i).tests (D.publicJob O i) (D.keyJob O i) S Q).tapeTests

def atBundle (i : Index) (V : Bundle i.2 (k u sel i)) (t : Str (b u i))
    (x : Str i.2) := (t,chooseRows (outer V) x)

theorem tape_suffix (test : D.SmallTape O i Q W S step bit g V t J) (hw : W ≤ Q)
    (fuel : ℕ) (st msg : Str W) (old : Option (Pair i.2)) (log : History Q W)
    {l : ℕ} (a : Fin (Q+1)) (ids : IDs l i.1) (bound : fuel ≤ l) (cnt : a.val = l)
    (hr : Matches (D.newReply O i W g V t J) a
      (fun z f => (((D.family O).code i).missing t f).bind (((D.family O).code i).after g V (ids z) f))) :
    FitsAt (D.tapePred O i S Q)
      (monitor queryEval (atBundle i V t) bit (interact step fuel st msg) (valid log a) old l)
      (fun z => ((D.family O).code i).after g V (ids z)) (fun _ => ((D.family O).code i).missing t) := by
  induction fuel generalizing l st msg old log a with
  | zero => simp [interact,monitor,FitsAt]
  | succ fuel ih =>
    cases l with
    | zero => omega
    | succ l =>
      have lt : fuel ≤ l := by omega
      simp only [interact]
      split
      · simp [monitor,FitsAt]
      split
      · cases old with
        | some v => simp [monitor,FitsAt]
        | none =>
          rw [monitor]
          exact ih _ _ _ log a ids (by omega) cnt hr
      split
      · simp [monitor,FitsAt]
      next f he =>
        rw [monitor,FitsAt]
        have hr' := PairMachine.tail _ hr
        have hn : (dec a).val = l := by simp [dec,cnt]
        let z := step (st,msg)
        let log' := Function.update log a z.2.2.2.1
        have eq : valid log' (dec a) =
            fun v => valid log a v ∧ Allowed queryEval f v :=
          MonitorMachine.write (by omega) log he
        rw [← eq]
        constructor
        · refine ⟨(request_size he).trans hw,?_⟩
          have small := test fuel (by omega) z.1 old log' (dec a) (ids 0) _ f he
          let c := (D.family O).code i
          have same (y : Branches u sel i × AnyInput.TapeFor f (k u sel i)) :
              D.tapeScore O i Q W step bit g V t J fuel z.1 old log' (dec a) (ids 0) f y =
              (c.after g V (ids 0) f (y.1,store y.2)).ex fun key =>
                (monitor queryEval (atBundle i V t) bit (interact (K := Key i) step fuel z.1
                  (buffer W key)) (valid log' (dec a)) old l).score
                  (fun j f => (c.missing t f).bind (c.after g V (ids j.succ) f)) := by
            unfold tapeScore tapeLaw
            rw [Law.pr_bind]
            apply Law.ex_congr
            intro key
            refine Eq.trans ?_ (monitor_eq step _ (atBundle i V t) bit fuel z.1 (buffer W key) old (dec a)
              (fun (j : Fin l) f => (c.missing t f).bind (c.after g V (ids j.succ) f)) lt hn log' hr')
            unfold tapeRun MonitorMachine.simulate probability
            rw [Law.pr_map]
            congr 1
            funext y
            simp [MonitorMachine.output]
          rw [funext same] at small
          exact small
        · intro key
          exact ih _ _ _ log' (dec a) (fun j => ids j.succ) lt hn hr'

theorem tape_fits (test : D.SmallTape O i Q W S step bit g V t J) (hw : W ≤ Q)
    (m : PublicMatrix (shortDim u i)) (z : Str ((D.family O).width i)) :
    FitsAt (D.tapePred O i S Q) (((D.family O).code i).watch (D.controller O i Q step)
      bit Q m z t V) (fun j => ((D.family O).code i).after g V (J j))
      (fun _ => ((D.family O).code i).missing t) := by
  have H := D.tape_suffix O test hw Q 0 (buffer W (m,z)) none 0
    (Fin.last Q) J le_rfl rfl (D.newMatches O i W g V t J)
  have ok : valid (n := i.2) (w := W) 0 (Fin.last Q) = fun _ => True := by
    funext v
    exact propext (iff_true_intro (fun j hj => False.elim (not_lt_of_ge (Fin.le_last j) hj)))
  rw [ok] at H
  exact H

end CompactFE.Dynamic.Construction

