module
public import FE.ReaderTopology
public import FE.ProgramFits
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A gate count for the generated topologies. The reader need only
fit the expanded compiler on polynomial input ranges. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs AnyInput Topology
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2300000
variable {κ c₀ u : ℕ} {sel : Bool} (D : Construction κ c₀ u sel)
variable {α : Type} {e : α → Complexity.Tree} {p : α → Index}

open Shared Filter

theorem query_size_bound {n o s : α → ℕ} (hn : PTime e n) (ho : PTime e o) (hs : PTime e s)
    (G : ∀ i, Gates (Fin (n i)) (Fin (o i)) (s i)) :
    PSize e (fun i => (⟨o i,s i,G i⟩ : Query (n i))) := by
  let W := fun i => Fin (n i) ⊕ F2 ⊕ Fin (s i)
  have bd : Bounded e W := .sum (Listed.fin hn).bounded
    (.sum (.const F2) (Listed.fin hs).bounded)
  have L := Listed.fin hs
  have ops : Bounded e (fun i => Fin (s i) → F2 → F2 → F2) := .pi L (.const _)
  have side : Bounded e (fun i => Fin (s i) → W i) := .pi L (bd.pull Sigma.fst PTree.self.fst)
  have out : Bounded e (fun i => Fin (o i) → W i) :=
    .pi (.fin ho) (bd.pull Sigma.fst PTree.self.fst)
  exact ho.size.pair (hs.size.pair ((ops.prod (side.prod (side.prod out))).psize
    (fun i => ((G i).op,(G i).left,(G i).right,(G i).out))))

theorem topology_bound {l : α → ℕ} {I Y : α → Type} [∀ i, Coded (Y i)] [∀ i, Bits (Y i)]
    {run : ∀ i, I i → Str (l i) → Y i} {F : ∀ i, Program (run i)} (h : PublicTopology e F) :
    PBound e (fun i => (F i).n + querySize (F i).f) := by
  have o : PTime e (fun i => (F i).f.1) := PTree.fst h.2.1
  have s : PTime e (fun i => (F i).f.2.1) := (PTree.snd h.2.1).fst
  exact (h.1.addNat (s.addNat o)).pbound

theorem fit_range {w : α → ℕ} (_hp : PTime e p)
    (bnd : PBound e w) (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) (c : ℕ) :
    ∀ᶠ l in atTop, ∀ i, (p i).1 = l → (e i).size ≤ (l+2)^c → w i ≤ 2^a u (p i) := by
  obtain ⟨d,h⟩ := bnd
  filter_upwards [below_tag hr hr' hu
    (show PolyBounded (fun l => ((l+2)^c+1)^d) by fun_prop)] with l hl
  intro i hi he
  subst l
  exact (h i).trans ((Nat.pow_le_pow_left (Nat.add_le_add_right he 1) d).trans hl)

abbrev Request := Σ i : Index, Query i.2

theorem request_bound : ∃ d : ℕ, ∀ x : Request, (enc x).size ≤
    ((enc (x.1,x.2.1,x.2.2.1)).size+1)^d := by
  let base := fun x : Request => enc (x.1,x.2.1,x.2.2.1)
  have i : PTime base (fun x => x.1) := PTree.self.fst
  have o : PTime base (fun x => x.2.1) := PTree.self.snd.fst
  have s : PTime base (fun x => x.2.2.1) := PTree.self.snd.snd
  have F := query_size_bound i.snd o s (fun x => x.2.2.2)
  exact i.size.pair F

end CompactFE.Dynamic.Construction
