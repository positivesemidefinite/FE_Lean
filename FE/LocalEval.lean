module
public import FE.LocalTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CompactFE.Topology.Local
open Complexity Cryptography Machine Dynamic AnyInput Stretch
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2600000
variable {α : Type} {e : α → Complexity.Tree} {p n k d l : α → ℕ} {D : ∀ i, Draw (d i)}
    {j : ∀ i, Fin (longSeed (d i))} {x : ∀ i, Str (p i)}

theorem active_time (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i)) (hj : PTime e j) (hp : PTime e p) (hx : PTime e x)
    {v : ∀ i, Wire (p i) × Node (longSeed (d i))} (hv : PTime e v) :
    PTime e fun i => active (D i) (j i) (x i) (v i) := by
  have B := expanding h hd hs hj hp hx hv.snd
  have W : PTime e fun i => (v i).1.elim id (x i) := by unfold id; ptime
  have A := xor_time W B.fst
  exact A.pair (PTime.app _ _ B.snd A)

theorem eval_time (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i)) (hj : PTime e j) (hp : PTime e p) (hx : PTime e x) (hl : PTime e l)
    {v : ∀ i, Piece (p i) (longSeed (d i)) (l i)} (hv : PTime e v) :
    PTime e fun i => eval (D i) (j i) (x i) (v i) := by
  let A := fun i => Row (longSeed (d i)) (l i) × Idx (Lbl (longSeed (d i)))
  let B := fun i => Source (longSeed (d i))
  let C := fun i => (Wire (p i) × Node (longSeed (d i))) × Idx (Lbl (longSeed (d i)))
  let S := fun i => B i ⊕ C i
  have P := (PSpace.const (e := e) F2).prod (PSpace.cube (Machine.long h))
  unfold eval
  apply PTime.sumElim hv
  · have V : PTime (ext e A) (fun u => u.2) := PTime.var
    have H := encrypting (e := ext e A) (d := fun u => d u.1) (D := fun u => D u.1) h.weaken (fun u => hd u.1) (fun u => hs u.1)
      hj.weaken hp.weaken hx.weaken hl.weaken V.fst
    exact PTime.bit (P.pull Sigma.fst PTree.self.fst).read V.snd H
  · apply PTime.sumElim (PTime.var (e := e) (ι := S))
    · have V : PTime (ext (ext e S) fun u => B u.1) (fun u => u.2) := PTime.var
      exact fetching (e := ext (ext e S) fun u => B u.1) (d := fun u => d u.1.1) (D := fun u => D u.1.1) h.weaken.weaken (fun u => hd u.1.1)
        (fun u => hs u.1.1) hj.weaken.weaken hp.weaken.weaken hx.weaken.weaken V
    · have V : PTime (ext (ext e S) fun u => C u.1) (fun u => u.2) := PTime.var
      have H := active_time (e := ext (ext e S) fun u => C u.1) (d := fun u => d u.1.1) (D := fun u => D u.1.1) h.weaken.weaken (fun u => hd u.1.1)
        (fun u => hs u.1.1) hj.weaken.weaken hp.weaken.weaken hx.weaken.weaken V.fst
      exact PTime.bit (P.pull (fun u : Σ t : Σ i, S i, C t.1 => u.1.1) PTree.self.fst.fst).read V.snd H

theorem piece_bound (hp : PTime e p) (hk : PTime e k) (hl : PTime e l) :
    Bounded e fun i => Piece (p i) (k i) (l i) := by
  have L := ((PSpace.const (e := e) F2).prod (PSpace.cube hk)).idx
  have S : Bounded e fun i => Source (k i) := .sum (.const F2) (PSpace.cube hk).bounded
  have N : Bounded e fun i => Node (k i) := .prod S
    (.pi (.const F2) (.pi (.fin hk.weaken) (PSpace.cube hk.weaken.weaken).bounded))
  have T : Bounded e fun i => F2 → F2 → Source (k i) :=
    .pi (.const F2) (.pi (.const F2) (S.pull (fun u : Σ _ : (Σ _ : α, F2), F2 => u.1.1) PTree.self.fst.fst))
  have A : Bounded e fun i => F2 → Address (k i) (l i) :=
    .pi (.const F2) (.pi L.weaken (PSpace.cube hl.weaken.weaken).bounded)
  have R : Bounded e fun i => Row (k i) (l i) :=
    .prod (.const (F2 × F2)) (N.prod (N.prod (N.prod (T.prod A))))
  exact .sum (R.prod L.bounded) (S.sum (.prod (.prod (.sum (.const F2)
    (Listed.fin hp).bounded) N) L.bounded))

end CompactFE.Topology.Local
