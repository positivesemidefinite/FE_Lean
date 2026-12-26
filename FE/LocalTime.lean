module
public import FE.LocalPiece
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

theorem following (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i)) (hj : PTime e j)
    {r : ∀ i, Str (longSeed (d i))} (hr : PTime e r) (hp : PTime e p) (hx : PTime e x) :
    PTime e fun i => follow (D i) (j i) (r i) (x i) :=
  PTime.app _ _ (path_time h hd hs hr hp hx) hj

theorem fetching (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i)) (hj : PTime e j) (hp : PTime e p) (hx : PTime e x)
    {v : ∀ i, Source (longSeed (d i))} (hv : PTime e v) :
    PTime e fun i => fetch (D i) (j i) (x i) (v i) := by
  unfold fetch
  apply PTime.sumElim hv
  · exact PTime.var
  · exact following (e := ext e fun i => Str (longSeed (d i))) (r := fun u => u.2) (D := fun u => D u.1) h.weaken (fun u => hd u.1) (fun u => hs u.1)
      hj.weaken PTime.var hp.weaken hx.weaken

theorem expanding (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i)) (hj : PTime e j) (hp : PTime e p) (hx : PTime e x)
    {v : ∀ i, Node (longSeed (d i))} (hv : PTime e v) :
    PTime e fun i => expand (D i) (j i) (x i) (v i) := by
  refine (fetching h hd hs hj hp hx hv.fst).pair (PTime.lam (.const F2)
    (PTime.lam (.fin (Machine.long h).weaken) ?_))
  exact following (D := fun u => D u.1.1) h.weaken.weaken (fun u => hd u.1.1)
    (fun u => hs u.1.1) hj.weaken.weaken hv.snd.unlam.unlam hp.weaken.weaken hx.weaken.weaken

theorem blocking (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i)) (hj : PTime e j) (hl : PTime e l)
    {r : ∀ i, Str (longSeed (d i))} (hr : PTime e r)
    {a : ∀ i, Address (longSeed (d i)) (l i)} (ha : PTime e a) :
    PTime e fun i => block (D i) (j i) (r i) (a i) := by
  have K := (PSpace.const (e := e) F2).prod (PSpace.cube (Machine.long h))
  unfold block
  refine PTime.bitsEquiv_symm K (PTime.lam K.idx ?_)
  exact following (D := fun u => D u.1) h.weaken (fun u => hd u.1) (fun u => hs u.1)
    hj.weaken hr.weaken hl.weaken ha.unlam

theorem plus (h : PTime e k) {a b : ∀ i, Lbl (k i)} (ha : PTime e a) (hb : PTime e b) :
    PTime e fun i => a i + b i := by
  change PTime e fun i => ((a i).1 + (b i).1,fun j => (a i).2 j + (b i).2 j)
  ptime

theorem xor_time {a b : α → F2} (ha : PTime e a) (hb : PTime e b) :
    PTime e fun i => a i + b i := by ptime

theorem encrypting (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i)) (hj : PTime e j) (hp : PTime e p) (hx : PTime e x) (hl : PTime e l)
    {v : ∀ i, Row (longSeed (d i)) (l i)} (hv : PTime e v) :
    PTime e fun i => encrypted (D i) (j i) (x i) (v i) := by
  have L := expanding h hd hs hj hp hx hv.snd.fst
  have R := expanding h hd hs hj hp hx hv.snd.snd.fst
  have O := expanding h hd hs hj hp hx hv.snd.snd.snd.fst
  have A := xor_time hv.fst.fst L.fst
  have B := xor_time hv.fst.snd R.fst
  have Z := fetching h hd hs hj hp hx (PTime.app _ _ (PTime.app _ _ hv.snd.snd.snd.snd.fst A) B)
  have init := (xor_time O.fst Z).pair (PTime.app _ _ O.snd Z)
  have left := blocking h hd hs hj hl (PTime.app _ _ L.snd A)
    (PTime.app _ _ hv.snd.snd.snd.snd.snd (PTime.const (0:F2)))
  have right := blocking h hd hs hj hl (PTime.app _ _ R.snd B)
    (PTime.app _ _ hv.snd.snd.snd.snd.snd (PTime.const (1:F2)))
  exact plus (Machine.long h) (plus (Machine.long h) init left) right
end CompactFE.Topology.Local
