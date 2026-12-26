module
public import FE.ItemCompiler
public import FE.BatchTime
public import Shared.Complexity.PolyTime.Machine.Gates
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Generating the four tables of a shared public gate list from a
uniform computation on the filled input. The computation can be partial
outside the set of valid fillings. Its output adapter is a projection. -/
noncomputable section
namespace CompactFE.Topology
open Complexity Cryptography Machine
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1900000
variable {α : Type} {e : α → Complexity.Tree} {n o s p : α → ℕ}
    {I Y : α → Type} [∀ i, Coded (Y i)] [∀ i, Bits (Y i)] [∀ i, Coded (Idx (Y i))]
    [∀ i, AddCommGroup (Y i)] [∀ i, LinearBits (Y i)]

theorem query_time {G : ∀ i, Gates (Fin (n i)) (Fin (o i)) (s i)}
    (ho : PTime e o) (h : UGates e G) :
    PTime e (fun i => (⟨o i,s i,G i⟩ : Query (n i))) := by
  have a := Listed.fin h.size
  exact PTree.node ho (PTree.node h.size ((PTime.lam a h.op).pair
    ((PTime.lam a h.left).pair ((PTime.lam a h.right).pair (PTime.lam (.fin ho) h.out)))))

def PublicTopology (e : α → Complexity.Tree)
    {run : ∀ i, I i → Str (p i) → Y i} (F : ∀ i, Program (run i)) :=
  PTime e (fun i => (F i).n) ∧ PTime e (fun i => (F i).f) ∧
  (∀ i, IsProj (F i).read) ∧
  PTime (ext e fun i => Str (F i).f.1) fun s => (F s.1).read s.2

theorem uniform_topology {run : ∀ i, I i → Str (p i) → Y i}
    (hn : PTime e n) (sy : PSpace e Y)
    (fill : ∀ i, I i → Str (p i) → Str (n i)) (proj : ∀ i x, IsProj (fill i x))
    (eval : PTime (fun u : Σ i, I i × Str (p i) => Complexity.Tree.node (e u.1)
      (enc (fill u.1 u.2.1 u.2.2))) fun u => run u.1 u.2.1 u.2.2) :
    ∃ F : ∀ i, Program (run i), PublicTopology e F ∧
      ∀ i, ∃ h : (F i).n = n i, ∀ x t j, (F i).input x t j = fill i x t (Fin.cast h j) := by
  let X := fun i => I i × Str (p i)
  let d := fun u : Σ i, X i => Complexity.Tree.node (e u.1) (enc (fill u.1 u.2.1 u.2.2))
  let a := fun i => Small.ordered (X := Y i) le_rfl
  have L := PTime.len sy.idx
  have G : PTime d fun u => (a u.1).write (run u.1 u.2.1 u.2.2) :=
    write_time (sy.pull Sigma.fst PTree.self.fst) (L.pull Sigma.fst PTree.self.fst) (fun _ => le_rfl) eval
  obtain ⟨s,C,H,eq⟩ := PTime.exists_uGates_on (X := X) (val := fun i v => fill i v.1 v.2)
    (f := fun i v => (a i).write (run i v.1 v.2)) G (.fin hn) (.fin L)
  let F : ∀ i, Program (run i) := fun i =>
    ⟨n i,⟨len (Y i),s i,C i⟩,fill i,proj i,(a i).read,
      fun x t => (congrArg (a i).read (eq i (x,t))).trans ((a i).left _),
      fun x y h t => (eq i (x,t)).trans ((congrArg (a i).write (congrFun h t)).trans (eq i (y,t)).symm)⟩
  refine ⟨F,⟨hn,query_time L H,fun i => (a i).readWire,?_⟩,fun i => ⟨rfl,fun _ _ _ => rfl⟩⟩
  exact read_time (sy.pull Sigma.fst PTree.self.fst) (fun _ => le_rfl) PTime.var

end CompactFE.Topology
