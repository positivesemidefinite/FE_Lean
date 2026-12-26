module
public import FE.OrderedPadding
public import FE.ClockedTests
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Polynomial-time packing and independent sampling of a computed
finite family of distributions with different output lengths. -/
noncomputable section
namespace CompactFE.Machine
open Complexity Cryptography Small
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1500000
variable {α : Type} {e : α → Complexity.Tree} {m : α → ℕ}
    {X : α → Type} [∀ i, Bits (X i)] [∀ i, AddCommGroup (X i)] [∀ i, LinearBits (X i)]
    [∀ i, Coded (X i)] [∀ i, Coded (Idx (X i))]

theorem write_time (sp : PSpace e X) (hm : PTime e m) (h : ∀ i, len (X i) ≤ m i)
    {x : ∀ i, X i} (hx : PTime e x) :
    PTime e fun i => (ordered (X := X i) (h i)).write (x i) := by
  have B := PTime.bits sp.read sp.idx hx
  have I := sp.idx
  change PTime e fun i => fun j : Fin (m i) =>
    ((allOf (Idx (X i))).map (Complexity.bits (x i)))[j.val]?.getD 0
  ptime

theorem read_time (sp : PSpace e X) (h : ∀ i, len (X i) ≤ m i)
    {x : ∀ i, Str (m i)} (hx : PTime e x) :
    PTime e fun i => (ordered (X := X i) (h i)).read (x i) :=
  wires_time sp h hx

variable {J : α → Type} [∀ i, Finite (J i)] [∀ i, Coded (J i)]
    {Y : ∀ i, J i → Type} [∀ i j, Coded (Y i j)]

theorem Sample.pi (hj : Listed e J) {μ : ∀ i j, Law (Y i j)}
    (h : Sample (ext e J) fun u => μ u.1 u.2) : Sample e (fun i => Law.pi (μ i)) := by
  obtain ⟨n,g,hn,hg,H⟩ := h
  let Ω := fun i => ∀ j : J i, Str (n ⟨i,j⟩)
  have R : PSpace e Ω := PSpace.pi hj (.cube hn)
  let F := fun i (r : Ω i) (j : J i) => g ⟨i,j⟩ (r j)
  have G : PTime (ext e Ω) (fun u => F u.1 u.2) := by
    have V : PTime (ext e Ω) (fun u => u.2) := PTime.var
    apply PTime.lam hj.weaken
    exact hg.pull (fun z : Σ u : Σ i, Ω i, J u.1 => ⟨⟨z.1.1,z.2⟩,z.1.2 z.2⟩)
      ((PTree.self.fst.fst.node PTree.self.snd).node V.unlam)
  have L (i) : Law.pi (μ i) = (unif (Ω i)).map (F i) := by
    have T (j : J i) := H ⟨i,j⟩
    exact (congrArg Law.pi (funext T)).trans (law_pi_eq_pi (fun j => g ⟨i,j⟩)).symm
  simp only [L]
  exact (Sample.space R).map (Y := fun i => ∀ j, Y i j) (f := F) G

end CompactFE.Machine
