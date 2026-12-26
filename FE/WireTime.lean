module
public import FE.RawTime
public import FE.StateWires
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Uniform implementations of the exact projections of the long generator. -/
noncomputable section
namespace CompactFE.Machine
open Complexity Cryptography Stretch
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1900000
variable {α : Type} {e : α → Complexity.Tree} {d m : α → ℕ}
    {Y : α → Type} [∀ i, Bits (Y i)] [∀ i, AddCommGroup (Y i)] [∀ i, LinearBits (Y i)]
    [∀ i, Coded (Y i)] [∀ i, Coded (Idx (Y i))]

theorem wires_time (hs : PSpace e Y) (fit : ∀ i, len (Y i) ≤ m i)
    {x : ∀ i, Str (m i)} (hx : PTime e x) :
    PTime e fun i => readWires (Y i) (fit i) (x i) := by
  have I := hs.idx
  unfold readWires
  apply PTime.bitsEquiv_symm hs
  polytime

theorem select_time (hs : PSpace e Y) (hm : ∀ i, 0 < m i)
    {x : ∀ i, Fin (len (Y i)) → Str (m i)} (hx : PTime e x) :
    PTime e fun i => selectBits (Y i) (hm i) (x i) := by
  have L := PTime.len hs.idx
  unfold selectBits
  apply wires_time hs
  polytime

theorem halves_time (h : PTime e m) {x : ∀ i, Str (2*m i)} (hx : PTime e x) :
    PTime e fun i => halves (m i) (x i) :=
  wires_time ((PSpace.cube h).prod (.cube h)) _ hx

theorem start_time (h : PTime e d) {x : ∀ i, Str (longSeed (d i))} (hx : PTime e x) :
    PTime e fun i => start (d i) (x i) := by
  have H : PSpace e (fun i => Blocks (d i)) :=
    .prod (.arrow (.fin (count h)) (.arrow (.fin h) (.cube (bits h)))) (.cube (short h))
  have C := wires_time H (fun _ => blocks_size _) hx
  let z := fun i => readWires _ (blocks_size (d i)) (x i)
  change PTime e (fun i => ((fun j k => readResidue (d i) ((z i).1 j k)),(z i).2))
  refine PTime.pair (PTime.lam (.fin (count h)) (PTime.lam (.fin h.weaken) ?_)) C.snd
  exact residue_time h.weaken.weaken C.fst.unlam.unlam

theorem state_bound (h : PTime e d) : Bounded e fun i => State (d i) :=
  .prod (.pi (.fin (count h)) (.pi (.fin h.weaken)
    (Listed.zmod (modulus_time h).weaken.weaken).bounded)) (PSpace.cube (short h)).bounded

end CompactFE.Machine
