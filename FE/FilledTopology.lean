module
public import FE.UniformTopology
public import FE.SharedCircuit
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A public topology with two secret filling modes. All filling
coordinates except the argument itself are hardwired for each instance. -/
noncomputable section
namespace CompactFE.Topology
open Complexity Cryptography Machine
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2100000
variable {α : Type} {e : α → Complexity.Tree} {p : α → ℕ}
    {I Y X : α → Type} [∀ i, Coded (Y i)] [∀ i, Bits (Y i)] [∀ i, Coded (Idx (Y i))]
    [∀ i, AddCommGroup (Y i)] [∀ i, LinearBits (Y i)]
    [∀ i, Coded (X i)] [∀ i, Bits (X i)] [∀ i, Coded (Idx (X i))]
    [∀ i, AddCommGroup (X i)] [∀ i, LinearBits (X i)]

def Generates (e : α → Complexity.Tree) (run : ∀ i, I i → Str (p i) → Y i)
    (fill : ∀ i, I i → Str (p i) → X i) :=
  ∃ F : ∀ i, Program (run i), PublicTopology e F ∧
    ∀ i, ∃ h : (F i).n = len (X i), ∀ u t j, (F i).input u t j =
      (Small.ordered (X := X i) le_rfl).write (fill i u t) (Fin.cast h j)

theorem filled_topology {run : ∀ i, I i → Str (p i) → Y i}
    (sx : PSpace e X) (sy : PSpace e Y)
    (fill : ∀ i, I i → Str (p i) → X i) (proj : ∀ i u, IsProj (fill i u))
    (g : ∀ i, X i → Y i) (hg : PTime (ext e X) fun s => g s.1 s.2)
    (correct : ∀ i u t, g i (fill i u t) = run i u t) : Generates e run fill := by
  let Z := fun i => I i × Str (p i)
  let a := fun i => Small.ordered (X := X i) le_rfl
  let F := fun i u t => (a i).write (fill i u t)
  have w (i u) : IsProj (F i u) := (a i).writeWire.comp (proj i u)
  let d := fun v : Σ i, Z i => Complexity.Tree.node (e v.1) (enc (F v.1 v.2.1 v.2.2))
  have b : PTime d (fun v => F v.1 v.2.1 v.2.2) := PTree.self.snd
  have inv : PTime d fun v => fill v.1 v.2.1 v.2.2 :=
    (read_time (sx.pull Sigma.fst PTree.self.fst) (fun _ => le_rfl) b).congr
      (fun v => ((a v.1).left _).symm)
  exact uniform_topology (PTime.len sx.idx) sy F w
    ((hg.pull (fun v : Σ i, Z i => ⟨v.1,fill v.1 v.2.1 v.2.2⟩) (PTree.self.fst.node inv)).congr
      (fun v => (correct _ _ _).symm))

end CompactFE.Topology
