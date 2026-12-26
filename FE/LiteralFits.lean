module
public import FE.LiteralBudget
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A continuation test at each admissible table request, including
requests made after the challenge. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs PairMachine Concrete Filter Dialogue Local
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2400000
variable {κ c₀ a₀ u : ℕ} {sel : Bool} {ρ : ℝ}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)
variable {i : Index} {Q W S : ℕ} {step : Step i.2 W} {v : Pair i.2}
    {g : Branches u sel i} {t : Str (b u i)} {J : IDs Q i.1}
    {y : Chosen u sel i} {a : Str i.2}

theorem table_suffix (test : D.SmallLiterals O i Q W S step v g t y a J) (hw : W ≤ Q)
    (fuel : ℕ) (st msg : Str W) (seen : Bool) {l : ℕ} (c : Fin (Q+1)) (ids : IDs l i.1)
    (bound : fuel ≤ l) (cnt : c.val = l)
    (hr : Matches (D.tableReply O i W g t y a J) c
      (fun z => D.tableOne O i g t y a (ids z))) :
    FitsAt (D.testCode O i S Q).tableTests
      (Dialogue.compile queryEval v (t,y) (interact step fuel st msg) seen l)
      (fun z => D.releaseOne O i g t y (ids z))
      (fun _ => Literals.selected (D.testCode O i 0 0).tables a) := by
  induction fuel generalizing l st msg seen c with
  | zero => simp [interact,compile,FitsAt]
  | succ fuel ih =>
    cases l with
    | zero => omega
    | succ l =>
      have lt : fuel ≤ l := by omega
      simp only [interact]
      split
      · simp [compile,FitsAt]
      split
      · rw [compile]
        split
        · exact ih _ _ _ c ids (by omega) cnt hr
        · simp [FitsAt]
      split
      · simp [compile,FitsAt]
      next f he =>
        rw [compile]
        split
        case isFalse => simp [FitsAt]
        rw [FitsAt]
        have hr' := PairMachine.tail _ hr
        have hn : (dec c).val = l := by simp [dec,cnt]
        let z := step (st,msg)
        constructor
        · refine ⟨(request_size he).trans hw,?_⟩
          have small := test.tables fuel (by omega) z.1 seen (dec c) (ids 0) _ f he
          have same (r : TableInput u sel i f) :
              D.tableScore O i Q W step v g t y a J fuel z.1 seen (dec c) (ids 0) f r =
              (D.releaseOne O i g t y (ids 0) f (store r.1,r.2)).ex fun key =>
                (Dialogue.compile queryEval v (t,y) (interact (K := Key i) step fuel z.1
                  (buffer W key)) seen l).score
                  (fun j => D.tableOne O i g t y a (ids j.succ)) := by
            unfold tableScore tableLaw
            rw [Law.pr_bind]
            apply Law.ex_congr
            intro key
            refine Eq.trans ?_ (score_eq step v _ (t,y) fuel z.1 (buffer W key) seen (dec c)
              (fun j : Fin l => D.tableOne O i g t y a (ids j.succ)) lt hr')
            unfold tableRun PairMachine.experiment scoreAt
            rw [Law.pr_map]
            congr 1
            funext r
            simp [PairMachine.output]
          rw [funext same] at small
          exact small
        · intro key
          exact ih _ _ _ (dec c) (fun j => ids j.succ) lt hn hr'

theorem table_fits (test : D.SmallLiterals O i Q W S step v g t y a J) (hw : W ≤ Q)
    (m : PublicMatrix (shortDim u i)) (z : Str ((D.family O).width i)) :
    let T := D.testCode O i S Q
    FitsAt T.tableTests (T.fiber (D.controller O i Q step) Q m z t v y)
      (Literals.release T.P J (T.literalPost g t J) y)
      (fun _ => Literals.selected T.tables a) :=
  D.table_suffix O test hw Q 0 (buffer W (m,z)) false (Fin.last Q) J le_rfl rfl
    (D.tableMatches O i W g t y a J)


end CompactFE.Dynamic.Construction
