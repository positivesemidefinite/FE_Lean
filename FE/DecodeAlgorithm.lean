module
public import FE.QueryNet
public import FE.GarbledTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The decoder computes its own wiring, deserializes the two auxiliary
labels, expands the active pads and evaluates the actual garbled table. -/
noncomputable section
namespace CompactFE.Machine
open Target Complexity Cryptography Dynamic AnyInput
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
variable {α : Type} {e : α → Complexity.Tree} {d n : α → ℕ} {D : ∀ i, Draw (d i)}
    {f : ∀ i, Query (n i)} {s : α → BitsOut} {v : ∀ i, Active (n i) (longSeed (d i))}

def readSheet {n d : ℕ} (T : Draw d) (f : Query n) (s : BitsOut) (v : Active n (longSeed d)) :
    Answer :=
  ⟨f.1,AnyInput.decode f (T.produce _) (load (SheetFor f (longSeed d)) s) v⟩

theorem readSheet_time (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i))
    (hn : PTime e n) (hf : PTime e f) (hz : PTime e s) (hv : PTime e v) :
    PTime e fun i => readSheet (D i) (f i) (s i) (v i) := by
  let T := fun i => Str (longSeed (d i))
  have p : GC.PadTime e (fun i => (D i).produce (Pke.Garble.Pads (longSeed (d i))
      (GC.Nodes (n i+2) (f i).1 (f i).2.1))) :=
    pads_time (e := ext e T) (D := fun p => D p.1) (r := fun p => p.2)
      (f := fun p => f p.1) h.weaken (fun p => hd p.1) (fun p => hs p.1)
      hn.weaken hf.weaken PTime.var
  have K := long h
  have sheet := load_time (sheet_space hn hf K) hz
  obtain ⟨l,r,o⟩ := network_time hn hf
  have out : PTime e (fun i => (f i).1) := PTree.fst hf
  have y := GC.decode_time (N := fun i => network (f i)) out K (nodes hn hf) l r o p
    (attach_time hn hv sheet.snd) sheet.fst
  exact PTree.node out y

end CompactFE.Machine
