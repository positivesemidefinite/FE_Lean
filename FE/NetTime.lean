module
public import FE.ConcreteNet
public import Shared.Complexity.PolyTime.Circuit.Gates
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Computing the predecessors of the explicit programmable network.
The tables of the two extra inputs require no choices or advice. -/
noncomputable section
namespace CompactFE.GC
open Complexity Cryptography
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
variable {α : Type} {e : α → Complexity.Tree} {n o s : α → ℕ}

theorem split_time (hn : PTime e n) {j : ∀ i, Fin (s i+n i)} (hj : PTime e j) :
    PTime e (fun i => splitPos (n i) (s i) (j i)) := by
  unfold splitPos
  ptime

@[ptime] theorem shift_time (hn : PTime e n) {z : ∀ i, Fin (n i) ⊕ F2 ⊕ Fin (s i)}
    (hz : PTime e z) : PTime e (fun i => shift (z i)) := by
  unfold shift inputPos gatePos
  ptime

theorem node_time {z : ∀ i, WideWire (n i) (s i)}
    {ok : ∀ i, Fin (s i+n i) → Prop} [∀ i, DecidablePred (ok i)]
    (hz : PTime e z) (hp : PDec (ext e fun i => Fin (s i+n i)) fun p => ok p.1 p.2) :
    PTime e (fun i => Pke.Gates.node (O := Fin (o i)) (ok i) (z i)) := by
  let node := fun i (r : WideWire (n i) (s i)) => r.elim
    (Sum.elim (fun j => Sum.inr (Sum.inr (Sum.inl j))) (fun j => Sum.inr (Sum.inl j)))
    (Sum.elim (fun c => Sum.inl c) fun g =>
      if ok i g then Sum.inr (Sum.inr (Sum.inr (Sum.inl g : Fin (s i+n i) ⊕ Fin (o i)))) else Sum.inl 0)
  have h : PTime e (fun i => node i (z i)) := by unfold node; ptime
  refine h.congr fun i => ?_
  unfold node
  rcases z i with (a|b)|c|d <;> rfl

variable {C : ∀ i, Gates (Fin (n i)) (Fin (o i)) (s i)}
theorem pre_time (hn : PTime e n) (hc : UGates e C) {j : ∀ i, Fin (s i+n i)} (hj : PTime e j) :
    PTime e (fun i => (prefixed (C i)).left (j i)) ∧
    PTime e (fun i => (prefixed (C i)).right (j i)) := by
  have E := split_time hn hj
  have L := hc.left
  have R := hc.right
  simp only [prefixed]
  constructor <;> ptime

theorem sources_time (hn : PTime e n) (hc : UGates e C) {j : ∀ i, Nodes (n i) (o i) (s i)}
    (hj : PTime e j) : PTime e fun i => (prefixed (C i)).sources (j i) := by
  unfold Pke.Gates.sources
  apply PTime.sumElim hj
  · ptime
  apply PTime.sumElim PTime.var
  · let E := ext (ext e fun i => Fin (s i+n i) ⊕ Fin (o i)) fun p => Fin (s p.1+n p.1)
    have hC : UGates E (fun p => C p.1.1) :=
      hc.pull (fun p : Σ z : Σ i, Fin (s i+n i) ⊕ Fin (o i), Fin (s z.1+n z.1) => p.1.1) PTree.self.fst.fst
    have H := pre_time hn.weaken.weaken hC PTime.var
    apply PTime.pair
    · exact node_time H.1 (by ptime)
    · exact node_time H.2 (by ptime)
  · apply PTime.pair
    · apply node_time
      · have ho := hc.out
        simp only [prefixed]
        ptime
      · ptime
    · ptime

theorem net_time (hn : PTime e n) (hc : UGates e C) (h : ∀ i, 2 ≤ n i)
    {j : ∀ i, Nodes (n i) (o i) (s i)} (hj : PTime e j) :
    PTime e (fun i => (explicitNet (C i) (h i)).left (j i)) ∧
    PTime e (fun i => (explicitNet (C i) (h i)).right (j i)) := by
  have H := sources_time hn hc hj
  simp only [explicitNet,Pke.Gates.net,Pke.Sources.second,Pke.Sources.first]
  unfold id
  constructor <;> ptime

end CompactFE.GC
