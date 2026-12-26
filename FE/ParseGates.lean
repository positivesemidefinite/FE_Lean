module
public import FE.ParseTables
public import Shared.Complexity.PolyTime.Circuit.Gates
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A total left inverse of the archive's circuit encoding. The arities
and the gate count are read before any of the four tables is built. -/
noncomputable section
namespace CompactFE.Parser
open Complexity Target Cryptography
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 24576

abbrev Wire (n s : ℕ) := Fin n ⊕ F2 ⊕ Fin s
def zeroWire (n s : ℕ) : Wire n s := .inr (.inl 0)

def gates (n o s : ℕ) (t : Complexity.Tree) : Gates (Fin n) (Fin o) s where
  op := table (Fin s) (0 : F2 → F2 → F2) t.fst
  left := table (Fin s) (zeroWire n s) t.snd.fst
  right := table (Fin s) (zeroWire n s) t.snd.snd.fst
  out := table (Fin o) (zeroWire n s) t.snd.snd.snd

def net (n o : ℕ) (t : Complexity.Tree) : Netlist (Fin n) (Fin o) :=
  ⟨number t.fst, gates n o (number t.fst) t.snd⟩
def candidate (n : ℕ) (t : Complexity.Tree) : Query n :=
  ⟨number t.fst, net n (number t.fst) t.snd⟩

section
variable {n o s : ℕ}

@[simp] theorem gates_enc (C : Gates (Fin n) (Fin o) s) : gates n o s (enc C) = C := by
  change Gates.mk (table (Fin s) _ (enc C.op)) (table (Fin s) _ (enc C.left))
    (table (Fin s) _ (enc C.right)) (table (Fin o) _ (enc C.out)) = C
  simp only [table_enc]

@[simp] theorem net_enc (C : Netlist (Fin n) (Fin o)) : net n o (enc C) = C := by
  rcases C with ⟨s,G⟩
  change (⟨number (enc s),gates n o (number (enc s)) (enc G)⟩ : Netlist (Fin n) (Fin o)) = _
  rw [number_enc,gates_enc]

@[simp] theorem candidate_enc (f : Query n) : candidate n (enc f) = f := by
  rcases f with ⟨o,C⟩
  change (⟨number (enc o),net n (number (enc o)) (enc C)⟩ : Query n) = _
  rw [number_enc,net_enc]
end

variable {α : Type} {e : α → Complexity.Tree} {t : α → Complexity.Tree}
    {n o s : α → ℕ}

theorem gates_time (hn : PTime e n) (ho : PTime e o) (hs : PTime e s) (h : PTree e t) :
    PTime e (fun i => gates (n i) (o i) (s i) (t i)) := by
  have wire : Listed e (fun i => Wire (n i) (s i)) := .sum (.fin hn) (.sum (.const F2) (.fin hs))
  have z : PTime e (fun i => zeroWire (n i) (s i)) := PTime.inr (PTime.inl (.const (0 : F2)))
  have a := table_time (.fin hs) (.const (F2 → F2 → F2)) (.const 0) h.fst
  have b := table_time (.fin hs) wire z h.snd.fst
  have c := table_time (.fin hs) wire z h.snd.snd.fst
  have d := table_time (.fin ho) wire z h.snd.snd.snd
  exact a.pair (b.pair (c.pair d))

theorem candidate_time (hn : PTime e n) (h : PTree e t) :
    PTime e (fun i => candidate (n i) (t i)) := by
  have a := number_time h.fst
  have b := number_time h.snd.fst
  exact PTree.node a (PTree.node b (gates_time hn a b h.snd.snd))

theorem eval_time {f : ∀ i, Query (n i)} (h : PTime e f)
    {x : ∀ i, Str (n i)} (hx : PTime e x) :
    PTime e (fun i => queryEval (f i) (x i)) := by
  have a : PTime e (fun i => (f i).1) := PTree.fst h
  have d : PTime e (fun i => ((f i).2.2.op,(f i).2.2.left,(f i).2.2.right,(f i).2.2.out)) :=
    (PTree.snd h).snd
  have c : UGates e (fun i => (f i).2.2) :=
    ⟨(PTree.snd h).fst,d.fst.unlam,d.snd.fst.unlam,d.snd.snd.fst.unlam,d.snd.snd.snd.unlam⟩
  exact PTree.node a ((c.run (.fin a)).pull (fun i => ⟨i,x i⟩) (PTree.self.node hx))

end CompactFE.Parser
