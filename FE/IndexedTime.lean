module
public import FE.Indexed
public import FE.LeafTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Addressed inner pads. A path has precisely the ceiling of the
base-two logarithm of the number of output positions. -/
noncomputable section
namespace CompactFE.Machine
open Complexity Cryptography Dynamic Stretch
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1500000
variable {α : Type} {e : α → Complexity.Tree} {d : α → ℕ} {D : ∀ i, Draw (d i)}
    {r : ∀ i, Str (longSeed (d i))} {j : ∀ i, Fin (longSeed (d i))}
    {X : α → Type} [∀ i, Bits (X i)] [∀ i, AddCommGroup (X i)] [∀ i, LinearBits (X i)]
    [∀ i, Coded (X i)] [∀ i, Coded (Idx (X i))]

omit [∀ i, LinearBits (X i)] [∀ i, AddCommGroup (X i)] in
theorem address_time (sp : PSpace e X) {a : ∀ i, Idx (X i)} (ha : PTime e a) :
    PTime e fun i => bin (Draw.depth (X i)) (rank (a i)).val := by
  have B := PTime.len sp.idx
  have A := rank_time sp.idx ha
  unfold bin binDigit Draw.depth
  ptime

theorem indexed_time (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i))
    (sp : PSpace e X) (hj : PTime e j) (hr : PTime e r) :
    PTime e fun i => (D i).indexed (X i) (j i) (r i) := by
  have I := sp.idx
  have L := (PTime.const 2).clog (PTime.len I)
  have A := address_time (e := ext e fun i => Idx (X i)) (X := fun z => X z.1)
    (sp.pull Sigma.fst PTree.self.fst) (a := fun z => z.2) PTime.var
  have B := path_time (D := fun z => D z.1) h.weaken (fun z => hd z.1) (fun z => hs z.1)
    hr.weaken L.weaken A
  unfold Draw.indexed Topology.randomBits
  apply PTime.bitsEquiv_symm sp
  exact PTime.lam I (PTime.app _ _ B hj.weaken)

end CompactFE.Machine
