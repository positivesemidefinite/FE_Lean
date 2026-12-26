module
public import FE.QueryNet
public import FE.GarbledTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Uniform truth tables of the very same network used for decoding. -/
noncomputable section
namespace CompactFE.GC
open Complexity Cryptography
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1500000
variable {α : Type} {e : α → Complexity.Tree} {n o s : α → ℕ}
    {C : ∀ i, Gates (Fin (n i)) (Fin (o i)) (s i)}

theorem ops_time (hn : PTime e n) (hc : UGates e C) :
    PTime e (fun i => (prefixed (C i)).op) := by
  apply PTime.lam (.fin (hc.size.addNat hn))
  have a := split_time (s := fun p : Σ i, Fin (s i+n i) => s p.1) hn.weaken PTime.var
  have B := PTime.lam (.fin hc.size) (f := fun i => (C i).op) hc.op
  simp only [prefixed]
  ptime

theorem table_entry_time (hn : PTime e n) (hc : UGates e C) (h : ∀ i, 2 ≤ n i)
    {j : ∀ i, Nodes (n i) (o i) (s i)} (hj : PTime e j)
    {a b : α → F2} (ha : PTime e a) (hb : PTime e b) :
    PTime e (fun i => (explicitNet (C i) (h i)).table (j i) (a i) (b i)) := by
  have H := sources_time hn hc hj
  have L := (net_time hn hc h hj).1
  have op := ops_time hn hc
  have read1 : PTime e (fun i => Pke.Sources.read ((explicitNet (C i) (h i)).left (j i))
      (a i) (b i) ((prefixed (C i)).sources (j i)).1) := by
    unfold Pke.Sources.read id
    ptime
  have read2 : PTime e (fun i => Pke.Sources.read ((explicitNet (C i) (h i)).left (j i))
      (a i) (b i) ((prefixed (C i)).sources (j i)).2) := by
    unfold Pke.Sources.read id
    ptime
  simp only [explicitNet,Pke.Gates.net] at read1 read2 ⊢
  ptime

theorem table_time (hn : PTime e n) (ho : PTime e o) (hc : UGates e C) (h : ∀ i, 2 ≤ n i) :
    PTime e (fun i => (explicitNet (C i) (h i)).table) := by
  let T := fun i => Nodes (n i) (o i) (s i)
  have H : Listed e T :=
    .sum (.fin hn) (.sum (.fin (hc.size.addNat hn)) (.fin ho))
  apply PTime.lam H
  apply PTime.lam (.const F2)
  apply PTime.lam (.const F2)
  let A := Σ p : Σ z : Σ i, T i, F2, F2
  let E := ext (ext (ext e T) fun _ => F2) fun _ => F2
  have base : PTree E (fun p => e p.1.1.1) := PTree.self.fst.fst.fst
  have H' := hc.pull (fun p : A => p.1.1.1) base
  exact table_entry_time (hn.pull _ base) H' (fun p => h p.1.1.1)
    (j := fun p => p.1.1.2) (a := fun p => p.1.2) (b := fun p => p.2)
    (PTree.self (e := E)).fst.fst.snd (PTree.self (e := E)).fst.snd PTime.var

end CompactFE.GC
