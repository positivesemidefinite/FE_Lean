module
public import FE.LeafTime
public import FE.EncWiring
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Mask removal is uniform given the two program interfaces for reading
a literal and decoding its garbled table. The key contains the query. -/
noncomputable section
namespace CompactFE.Machine
open Target Complexity Cryptography Dynamic Dynamic.Construction
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1400000

variable {α : Type} {e : α → Complexity.Tree} {d n l : α → ℕ} {D : ∀ i, Draw (d i)}
theorem sub_label {k : α → ℕ} (hk : PTime e k) {x y : ∀ i, Lbl (k i)}
    (hx : PTime e x) (hy : PTime e y) : PTime e (fun i => x i - y i) := by
  change PTime e (fun i => ((x i).1 - (y i).1,fun j => (x i).2 j - (y i).2 j))
  ptime

theorem unwrap_time (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i))
    (hn : PTime e n) (hl : PTime e l) {j : ∀ i, Str (l i)} (hj : PTime e j)
    {r : ∀ i, Rows (n i) (longSeed (d i))} (hr : PTime e r)
    {x : ∀ i, Active (n i) (longSeed (d i))} (hx : PTime e x) :
    PTime e fun i => unwrap (leaf ((D i).produce _) ((D i).produce _)) (j i) (r i) (x i) := by
  unfold unwrap
  apply PTime.lam (.fin hn)
  refine sub_label (long h).weaken ?_ ?_
  · ptime
  · exact mask_time (e := ext e fun i => Fin (n i)) (d := fun p => d p.1)
      (l := fun p => l p.1) (r := fun p => (x p.1 p.2).2) (j := fun p => j p.1)
      (D := fun p => D p.1) h.weaken (fun p => hd p.1)
      (fun p => hs p.1) hx.unlam.snd hl.weaken hj.weaken

abbrev ReadInput (u : ℕ) (i : Index) := Query i.2 × BitsOut × Str (b u i)
abbrev DecodeInput (u : ℕ) (sel : Bool) (i : Index) := Query i.2 × BitsOut × Active i.2 (k u sel i)

variable {u : ℕ} {sel : Bool} (L : ∀ i, Draw (longDim u sel i))
    (F : ∀ i, ReadInput u i → Literal i.2 (k u sel i) BitsOut)
    (V : ∀ i, DecodeInput u sel i → Answer)

def decrypt (i : Index) (z : Key i × Cipher u sel i) : Answer :=
  let w := F i (z.1.1,z.1.2.2,z.2.1)
  V i (z.1.1,w.1,unwrap (leaf ((L i).produce _) ((L i).produce _)) z.1.2.1 w.2 z.2.2)

theorem decryption (h : ∀ i, (L i).sampler = Interval.sampler (lp u sel i))
    (hf : Efficient F) (hv : Efficient V) : Efficient (decrypt L F V) := by
  let A := Σ i : Index, Key i × Cipher u sel i
  have p : PTime enc (fun x : A => x.1) := PTree.self.fst
  have l := (dims p u sel).2
  have q : PTime enc (fun x : A => x.2.1.1) := PTree.self.snd.fst.fst
  have j : PTime enc (fun x : A => x.2.1.2.1) := PTree.self.snd.fst.snd.fst
  have v : PTime enc (fun x : A => x.2.1.2.2) := PTree.self.snd.fst.snd.snd
  have t : PTime enc (fun x : A => x.2.2.1) := PTree.self.snd.snd.fst
  have c : PTime enc (fun x : A => x.2.2.2) := PTree.self.snd.snd.snd
  unfold Efficient at hf hv
  let w := fun x : A => F x.1 (x.2.1.1,x.2.1.2.2,x.2.2.1)
  have hw : PTime enc w := hf.ptime.pull (fun x : A => ⟨x.1,x.2.1.1,x.2.1.2.2,x.2.2.1⟩)
    (PTree.node p (q.pair (v.pair t)))
  let z := fun x : A => unwrap (leaf ((L x.1).produce _) ((L x.1).produce _))
    x.2.1.2.1 (w x).2 x.2.2.2
  have hz : PTime enc z :=
    unwrap_time (D := fun (x : A) => L x.1) l (fun x => lp u sel x.1) (fun x => h x.1)
      p.snd p.fst j hw.snd c
  exact (hv.ptime.pull (fun x : A => ⟨x.1,x.2.1.1,(w x).1,z x⟩)
    (PTree.node p (q.pair (hw.fst.pair hz)))).polyTime

end CompactFE.Machine
