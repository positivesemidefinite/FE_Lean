module
public import FE.LayoutTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CompactFE.Machine
open Complexity Cryptography Small Dynamic ThreeXors.Paper
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1500000
variable {α : Type} {e : α → Complexity.Tree} {κ c₀ a₀ z : ℕ} {O : Obf κ c₀ a₀}
    {P : α → ObfuscatorParameters κ c₀}
open Topology
variable {I V J Y : α → Type} [∀ i, Fintype (V i)] [∀ i, Coded (V i)]
    [∀ i, Fintype (J i)] [∀ i, Coded (J i)] {p k : α → ℕ}
    (A : ∀ i, Layout (p i) (k i) (I i) (V i) (J i) F2 (Y i))
    (jobs : ∀ i j, Job κ c₀ ((A i).item j))

omit [∀ i, Coded (V i)] in
theorem layout_eval [∀ i, Coded (Y i)] (ho : ObfuscationWorks κ c₀ a₀ z O)
    (hj : Listed e J) (hp : PTime (ext e J) fun u => (jobs u.1 u.2).p)
    (hl : PTime (ext e J) fun u => (jobs u.1 u.2).p.length a₀)
    {w : ∀ i, Str ((A i).print (fun j => (jobs i j).print O)).width} (hw : PTime e w)
    {x : ∀ i, Str (p i)}
    (hx : PTime (ext e J) fun u => (jobs u.1 u.2).compile.input (x u.1))
    (hy : PTime (ext (ext e J) fun u => Str (jobs u.1 u.2).p.t)
      fun s => (jobs s.1.1 s.1.2).compile.output s.2)
    (hd : PTime (ext e fun i => J i → F2) fun u => (A u.1).decode u.2) :
    PTime e fun i => ((A i).print (fun j => (jobs i j).print O)).eval (w i) (x i) := by
  let T := fun i => (A i).Listing (fun j => (jobs i j).print O)
  let r := fun i => (ordered (X := T i) le_rfl).read (w i)
  have R : PTime e r := read_time (listing_space A jobs hj hl O) (fun _ => le_rfl) hw
  have B := job_eval (fun u : Σ i, J i => jobs u.1 u.2) ho hp hl
    (w := fun u => r u.1 u.2) R.unlam (x := fun u => x u.1) hx hy
  exact hd.pull (fun i => ⟨i,fun j => ((jobs i j).print O).eval (r i j) (x i)⟩)
    (PTree.self.node (PTime.lam hj B))
end CompactFE.Machine
