module
public import FE.StreamTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The tree traversal, label masks, garbling coins and all row pads use
one and the same long generator. No table of seeds is passed as advice. -/
noncomputable section
namespace CompactFE.Machine
open Complexity Cryptography Dynamic AnyInput
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1500000
variable {α : Type} {e : α → Complexity.Tree} {d n l : α → ℕ}
    {D : ∀ i, Draw (d i)}
    {r : ∀ i, Str (longSeed (d i))} {j : ∀ i, Str (l i)}

theorem path_time (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i))
    (hr : PTime e r) (hl : PTime e l) (hj : PTime e j) :
    PTime e fun i => ggm ((D i).produce (Str (longSeed (d i)) × Str (longSeed (d i))))
      (r i) (List.ofFn (j i)) := by
  let R := fun i => Str (longSeed (d i))
  have a : PTime (ext e R) (fun p => (D p.1).produce (R p.1 × R p.1) p.2) :=
    produce_time (e := ext e R) (d := fun p => d p.1) (Y := fun p => R p.1 × R p.1)
      (x := fun p => p.2) (D := fun p => D p.1) h.weaken (fun p => hd p.1) (fun p => hs p.1)
      (.prod (.cube (long h).weaken) (.cube (long h).weaken)) PTime.var
  have t : PTime e (fun i => List.ofFn (j i)) := PTime.ofFn hl hj.unlam
  unfold ggm
  refine PTime.foldl (PSpace.cube (long h)).bounded t hr ?_
  unfold halfAt
  ptime

theorem mask_time (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i))
    (hr : PTime e r) (hl : PTime e l) (hj : PTime e j) :
    PTime e fun i => leaf ((D i).produce _) ((D i).produce (Lbl (longSeed (d i)))) (r i) (j i) :=
  produce_time h hd hs (.prod (.const F2) (.cube (long h))) (path_time h hd hs hr hl hj)

theorem nodes {f : ∀ i, Query (n i)} (hn : PTime e n) (hf : PTime e f) :
    Listed e (fun i => GC.Nodes (n i+2) (f i).1 (f i).2.1) := by
  have s : PTime e (fun i => (f i).2.1) := (PTree.snd hf).fst
  have o : PTime e (fun i => (f i).1) := PTree.fst hf
  have m := hn.addNat (.const 2)
  exact .sum (.fin m) (.sum (.fin (s.addNat m)) (.fin o))

theorem tape_time (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i))
    {f : ∀ i, Query (n i)} (hn : PTime e n) (hf : PTime e f) (hr : PTime e r) :
    PTime e fun i => (D i).produce (TapeFor (f i) (longSeed (d i))) (r i) := by
  have m := hn.addNat (.const 2)
  have k := PSpace.cube (long h)
  exact produce_time h hd hs (.prod
    (.prod (.cube m) (.arrow (.fin m) (.arrow (.const F2) k)))
    (.arrow (nodes hn hf) (.prod (.const F2) (.arrow (.const F2) k)))) hr

theorem pads_time (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i))
    {f : ∀ i, Query (n i)} (hn : PTime e n) (hf : PTime e f) (hr : PTime e r) :
    PTime e fun i => (D i).produce (Pke.Garble.Pads (longSeed (d i))
      (GC.Nodes (n i+2) (f i).1 (f i).2.1)) (r i) :=
  produce_time h hd hs (.arrow (.prod (.prod (nodes hn hf) (.const (F2 × F2))) (.const F2))
    (.prod (.const F2) (.cube (long h)))) hr

end CompactFE.Machine
