module
public import FE.ParseGates
public import Shared.Complexity.PolyTime.Bridge
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The controller interface, including malformed and truncated requests.
The final prefix test is on the original input, so incomplete parse trees
or noncanonical tables cannot change the meaning of a request. -/
noncomputable section
namespace CompactFE.Parser
open Complexity Target Cryptography
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 24576

def read (n : ℕ) (s : List Bool) : Option (Query n) :=
  let f := candidate n (Complexity.Tree.parse s).fst
  if encode f <+: s then some f else none

theorem read_valid {n : ℕ} (f : Query n) {s : List Bool} (h : encode f <+: s) :
    read n s = some f := by
  obtain ⟨r,rfl⟩ := h
  simp [read,encode,Complexity.Tree.parse_word_append,Complexity.Tree.fst]

theorem read_request {w : ℕ} (n : ℕ) (x : Str w) :
    read n (List.ofFn fun j => decide (x j = 1)) = request x := by
  unfold request
  split
  · rename_i h; exact read_valid h.choose h.choose_spec
  · rename_i h
    unfold read
    dsimp -failIfUnchanged only
    rw [if_neg (fun e => h ⟨_,e⟩)]

variable {α : Type} {e : α → Complexity.Tree} {w n : α → ℕ}
theorem read_time (hn : PTime e n) {s : α → List Bool} (h : PTime e s) :
    PTime e (fun i => read (n i) (s i)) := by
  have c := candidate_time hn (PTree.parse h).fst
  unfold read
  ptime

theorem request_time (hn : PTime e n) (hw : PTime e w) {x : ∀ i, Str (w i)}
    (hx : PTime e x) : PTime e (fun i => request (n := n i) (x i)) := by
  have a : PTime e (fun i => List.ofFn fun j => decide (x i j = 1)) := by ptime
  exact (read_time hn a).congr fun _ => (read_request ..).symm

theorem buffer_time {X : α → Type} [∀ i, Coded (X i)] (hw : PTime e w)
    {x : ∀ i, X i} (hx : PTime e x) : PTime e (fun i => buffer (w i) (x i)) := by
  unfold buffer
  ptime

theorem request_uniform : Efficient (fun i : Index => request (n := i.1) (w := i.2)) := by
  let A := Σ i : Index, Str i.2
  have n : PTime enc (fun p : A => p.1.1) := PTree.self.fst.fst
  have w : PTime enc (fun p : A => p.1.2) := PTree.self.fst.snd
  have x : PTime enc (fun p : A => p.2) := PTree.self.snd
  exact (request_time n w x).polyTime

theorem eval_uniform : Efficient (fun n (z : Query n × Str n) => queryEval z.1 z.2) :=
  (eval_time (n := fun p : Σ n, Query n × Str n => p.1) (f := fun p => p.2.1)
    (x := fun p => p.2.2) (e := enc) (by ptime) (by ptime)).polyTime

end CompactFE.Parser
