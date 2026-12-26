module
public import FE.PairTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A nonuniform controller step has a short advice string. We do not
assume that the observer can be chosen uniformly across parameters. -/
noncomputable section
namespace CompactFE.PairMachine
open Target Complexity Cryptography
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1200000
variable {α : Type} {e : α → Complexity.Tree} {s : α → ℕ}

theorem advice {X Y : α → Type}
    [∀ i, Bits (X i)] [∀ i, Coded (X i)] [∀ i, Coded (Idx (X i))]
    [∀ i, Bits (Y i)] [∀ i, Coded (Y i)] [∀ i, Coded (Idx (Y i))]
    (hx : PSpace e X) (hy : PSpace e Y)
    {f : ∀ i, X i → Y i} (hs : PBound e s) (h : ∀ i, HasCirc (f i) (s i)) :
    ∃ d : α → Complexity.Tree, PBound e (fun i => (d i).size) ∧ PTree d e ∧
      PTime (ext d X) (fun p => f p.1 p.2) := by
  choose C hC using fun i => hasCirc_iff_gates.1 (h i)
  obtain ⟨z,hz,hg⟩ := exists_uGates C hx.idx hy.idx hs
  let d := fun i => Complexity.Tree.node (e i) (z i)
  have he : PTree d e := PTree.self.fst
  have ha : PTree d z := PTree.self.snd
  refine ⟨d,(PBound.size.add hz).add (.const 1),he,?_⟩
  let E := ext d X
  have hp : PTree E (fun p => e p.1) := PTree.self.fst.fst
  have bitsX : PTime E (fun p => bits p.2) :=
    PTime.bits (hx.read.pull _ hp) (hx.idx.pull _ hp) PTime.var
  have run := (hg.pull id ha).run (hy.idx.pull id he)
  have val : PTime E (fun p => bits (f p.1 p.2)) :=
    (run.pull (fun p : Σ i, X i => ⟨p.1,bits p.2⟩) (PTree.self.fst.node bitsX)).congr
      (fun p => (hC p.1 p.2).symm)
  exact hy.write.pull (fun p : Σ i, X i => ⟨p.1,f p.1 p.2⟩) (hp.node val)

theorem step_advice {n w : α → ℕ} (hn : PTime e n) (hw : PTime e w)
    {step : ∀ i, Step (n i) (w i)} (hs : PBound e s) (h : ∀ i, HasCirc (step i) (s i)) :
    ∃ d : α → Complexity.Tree, PBound e (fun i => (d i).size) ∧ PTree d e ∧ StepTime d step := by
  have W := PSpace.cube hw
  have N := PSpace.cube hn
  have B := PSpace.const (e := e) Bool
  exact advice (f := step) (W.prod W) (W.prod (B.prod (B.prod (W.prod (N.prod N))))) hs h

end CompactFE.PairMachine
