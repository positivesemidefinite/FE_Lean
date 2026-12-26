module
public import FE.IndexedTime
public import FE.DecodeAlgorithm
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Computing the decoding map of an expanded layout. -/
noncomputable section
namespace CompactFE.Machine
open Target Complexity Cryptography Dynamic AnyInput Topology
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1600000
variable {α : Type} {e : α → Complexity.Tree} {d n k : α → ℕ} {D : ∀ i, Draw (d i)}
    {f : ∀ i, Query (n i)} {j : ∀ i, Fin (longSeed (d i))}

theorem message_space (hn : PTime e n) (hf : PTime e f) (hk : PTime e k) :
    PSpace e fun i => Message (f i) (k i) :=
  .prod (sheet_space hn hf hk) (.arrow (.fin hn) (.prod (.const F2) (.cube hk)))

theorem indexed_pads (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i))
    (hn : PTime e n) (hf : PTime e f) (hj : PTime e j) :
    GC.PadTime e (fun i => (D i).indexed (Pke.Garble.Pads (longSeed (d i))
      (GC.Nodes (n i+2) (f i).1 (f i).2.1)) (j i)) := by
  let T := fun i => Str (longSeed (d i))
  have spc : PSpace e (fun i => Pke.Garble.Pads (longSeed (d i))
      (GC.Nodes (n i+2) (f i).1 (f i).2.1)) :=
    .arrow (.prod (.prod (nodes hn hf) (.const (F2 × F2))) (.const F2))
      (.prod (.const F2) (.cube (long h)))
  exact indexed_time (e := ext e T) (D := fun u => D u.1) (r := fun u => u.2)
    h.weaken (fun u => hd u.1) (fun u => hs u.1) (spc.pull Sigma.fst PTree.self.fst)
    hj.weaken PTime.var

theorem indexed_decode (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i))
    (hn : PTime e n) (hf : PTime e f) (hj : PTime e j)
    {w : ∀ i, Idx (Message (f i) (longSeed (d i))) → F2} (hw : PTime e w) :
    PTime e fun i =>
      let z := (bitsEquiv (Message (f i) (longSeed (d i)))).symm (w i)
      AnyInput.decode (f i) ((D i).indexed _ (j i)) z.1 z.2 := by
  have K := long h
  have R := PTime.bitsEquiv_symm (message_space hn hf K) hw
  obtain ⟨l,r,o⟩ := network_time hn hf
  have out : PTime e (fun i => (f i).1) := PTree.fst hf
  exact GC.decode_time (N := fun i => network (f i)) out K (nodes hn hf) l r o
    (indexed_pads h hd hs hn hf hj) (attach_time hn R.snd R.fst.snd) R.fst.fst

end CompactFE.Machine
