module
public import FE.GarbleAlgorithm
public import FE.TableTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The two garbling algorithms with variable input and output lengths.
The same tape and representation are used for every query size. -/
noncomputable section
namespace CompactFE.Machine
open Target Complexity Cryptography Dynamic AnyInput
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
variable {α : Type} {e : α → Complexity.Tree} {d n k : α → ℕ} {D : ∀ i, Draw (d i)}
    {f : ∀ i, Query (n i)} {r : ∀ i, TapeFor (f i) (longSeed (d i))}

theorem tape_space (hn : PTime e n) (hf : PTime e f) (hk : PTime e k) :
    PSpace e fun i => TapeFor (f i) (k i) := by
  have m := hn.addNat (.const 2)
  have K := PSpace.cube hk
  exact .prod (.prod (.cube m) (.arrow (.fin m) (.arrow (.const F2) K)))
    (.arrow (nodes hn hf) (.prod (.const F2) (.arrow (.const F2) K)))

theorem encode_sheet (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i))
    (hn : PTime e n) (hf : PTime e f) (hr : PTime e r) :
    PTime e fun i => AnyInput.encode (f i) ((D i).produce _) (r i) := by
  let T := fun i => Str (longSeed (d i))
  have p : GC.PadTime e (fun i => (D i).produce (Pke.Garble.Pads (longSeed (d i))
      (GC.Nodes (n i+2) (f i).1 (f i).2.1))) :=
    pads_time (e := ext e T) (D := fun p => D p.1) (r := fun p => p.2)
      (f := fun p => f p.1) h.weaken (fun p => hd p.1) (fun p => hs p.1)
      hn.weaken hf.weaken PTime.var
  have K := long h
  obtain ⟨l,r',o⟩ := network_time hn hf
  have out : PTime e (fun i => (f i).1) := PTree.fst hf
  have table := GC.table_time (hn.addNat (.const 2)) out (expanded_gates hf) (fun _ => by omega)
  have y := GC.encode_time (N := fun i => network (f i)) (hn.addNat (.const 2)) out K
    (nodes hn hf) l r' o table p hr
  unfold AnyInput.encode shorten
  ptime

theorem encode_string (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i))
    (hn : PTime e n) (hf : PTime e f) {z : α → BitsOut} (hz : PTime e z) :
    PTime e fun i => Core.save (f i) (AnyInput.encode (f i) ((D i).produce _)
      (load (TapeFor (f i) (longSeed (d i))) (z i))) := by
  have g := encode_sheet h hd hs hn hf (load_time (tape_space hn hf (long h)) hz)
  exact (store_time (sheet_space hn hf (long h)) g.fst).pair g.snd

end CompactFE.Machine
