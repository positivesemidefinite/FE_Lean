module
public import FE.Target
public import Shared.Complexity.PolyTime.Calculus.Parse
public import Shared.Complexity.PolyTime.Calculus.MoreLists
public import Shared.Complexity.PolyTime.Binary.Nat
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Total recovery of unary fields and finite tables. Malformed graphs
may yield arbitrary values. Acceptance will check the entire encoding. -/
noncomputable section
namespace CompactFE.Parser
open Complexity
open scoped Classical
set_option maxHeartbeats 1300000

def spine : Tree → List Tree
  | .nil => []
  | .node a b => a :: spine b

@[simp] theorem enc_spine (t : Tree) : enc (spine t) = t := by
  induction t with
  | nil => rfl
  | node a b _ ih => exact congrArg (Complexity.Tree.node a) ih

def number (t : Tree) := t.size / 2
@[simp] theorem number_enc (n : ℕ) : number (enc n) = n := by
  rw [number,size_enc_nat]; omega

section
variable {I V : Type} [Coded I] [Finite I] [Coded V] [Finite V]

def table (I : Type) [Coded I] (v : V) (t : Tree) (i : I) : V :=
  ((allOf V).find? fun w => decide (Complexity.Tree.node (enc i) (enc w) ∈ spine t)).getD v

omit [Finite V] in
theorem member (f : I → V) (i : I) (w : V) :
    Complexity.Tree.node (enc i) (enc w) ∈ spine (enc f) ↔ w = f i := by
  have E : spine (enc f) = (allOf I).map fun j => Complexity.Tree.node (enc j) (enc (f j)) := by
    apply enc_injective
    rw [enc_spine]
    change Tree.ofList (((allOf I).map fun j => (⟨j,f j⟩ : Σ _ : I, V)).map enc) = _
    simp only [show ∀ l : List Tree, enc l = Tree.ofList (l.map enc) from fun _ => rfl,List.map_map]
    rfl
  rw [E]
  simp [enc_injective.eq_iff,eq_comm]

@[simp] theorem table_enc (f : I → V) (v : V) : table I v (enc f) = f := by
  funext i
  let p := fun (w : V) => decide (Complexity.Tree.node (enc i) (enc w) ∈ spine (enc f))
  have ok : ((allOf V).find? p).isSome := List.find?_isSome.2
    ⟨f i,mem_allOf _,decide_eq_true ((member ..).2 rfl)⟩
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.1 ok
  have val : w = f i := by simpa [p, member] using List.find?_some hw
  change ((allOf V).find? p).getD v = _
  rw [hw,val]; rfl
end

variable {α : Type} {e : α → Tree} {t : α → Tree}
theorem spine_time (h : PTree e t) : PTime e (fun i => spine (t i)) :=
  h.congr fun _ => enc_spine _

theorem number_time (h : PTree e t) : PTime e (fun i => number (t i)) := by
  have H : PTime e (fun i => (t i).size) := (ptime_size (e := id)).pull t h
  unfold number; ptime

theorem table_time {I V : α → Type} [∀ i, Coded (I i)] [∀ i, Finite (I i)]
    [∀ i, Coded (V i)] [∀ i, Finite (V i)] {v : ∀ i, V i}
    (hi : Listed e I) (hw : Listed e V) (hv : PTime e v) (ht : PTree e t) :
    PTime e (fun i => table (I i) (v i) (t i)) := by
  have a := spine_time ht
  unfold table
  apply PTime.lam hi
  refine PTime.optionGetD (PTime.find? (PTime.allOf hw).weaken ?_) hv.weaken
  have b := a.weaken (ι := I)
  ptime
  exact PTree.self.fst.snd.node PTree.self.snd

end CompactFE.Parser
