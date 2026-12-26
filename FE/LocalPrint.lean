module
public import FE.LocalCorrect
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

variable {Γ : α → Type} [∀ i, Fintype (Γ i)] [∀ i, Coded (Γ i)]
    {o : α → ℕ} {N : ∀ i, Pke.Net (Fin (n i)) (Fin (n i)) (Γ i) (Fin (o i))}
    {r : ∀ i, Roots (n i) (k i) (Γ i)}

theorem rows_time (hk : PTime e k) (hg : Listed e Γ)
    (hr : PTime e r) (hl : PTime e fun i => (N i).left)
    (hi : PTime e fun i => (N i).right) (ht : PTime e fun i => (N i).table) :
    PTime e fun i => extract (r i) (N i) := by
  let R := fun i => Pke.Garble.Row (Γ i)
  have L : Listed e R := .prod hg (.const (F2 × F2))
  have K := (PSpace.const (e := e) F2).prod (PSpace.cube hk)
  have A : PTime e (fun i => (addresses (k := k i) (Γ := Γ i))) := by
    have H : PSpace e (fun i => Pke.Garble.Pads (k i) (Γ i)) := .arrow (.prod L (.const F2)) K
    apply PTime.lam L
    apply PTime.lam (.const F2)
    apply PTime.lam K.idx.weaken.weaken
    let T := Σ u : Σ a : Σ i, R i, F2, Idx (Lbl (k u.1.1))
    let base := ext (ext (ext e R) fun _ => F2) fun u => Idx (Lbl (k u.1.1))
    have Z : PTree base (fun u : T => e u.1.1.1) := PTree.self.fst.fst.fst
    exact address_time (H.pull (fun u : T => u.1.1.1) Z)
      (a := fun u => ⟨(u.1.1.2,u.1.2),u.2⟩) ((PTree.self.fst.fst.snd.node PTree.self.fst.snd).node PTree.self.snd)
  unfold extract previous select gate
  ptime

theorem piece_time {f : ∀ i, Query (n i)} (hn : PTime e n) (hf : PTime e f) (hk : PTime e k)
    {w : ∀ i, Fin (n i) → Wire (p i)} (hw : PTime e w)
    {roots : ∀ i, Root (Idx (TapeFor (f i) (k i))) (k i)} (hr : PTime e roots)
    {v : ∀ i, Idx (Message (f i) (k i))} (hv : PTime e v) :
    PTime e fun i => piece (f i) (w i) (roots i) (v i) := by
  obtain ⟨hl,hi,ho⟩ := network_time hn hf
  have out : PTime e (fun i => (f i).1) := PTree.fst hf
  have ht := GC.table_time (hn.addNat (.const 2)) out (expanded_gates hf) (fun _ => by omega)
  have A := rows_time (N := fun i => network (f i)) hk (nodes hn hf) hr hl hi ht
  unfold piece select gate
  ptime

end CompactFE.Topology.Local
