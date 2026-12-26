module
public import FE.Amplify
public import FE.JobTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A common root per tape bit and independent random coins per
published job. Only the ordinary items are printed by this algorithm. -/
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
abbrev BatchRoot (V : α → Type) (k : α → ℕ) (i : α) := Root (V i) (k i)

theorem layout_real (ho : ObfuscationWorks κ c₀ a₀ z O)
    (hv : Listed e V) (hj : Listed e J) (hk : PTime e k)
    (hp : PTime (ext e J) fun u => (jobs u.1 u.2).p)
    (hl : PTime (ext e J) fun u => (jobs u.1 u.2).p.length a₀)
    {x : ∀ i, I i}
    (hc : PTime (ext (ext e (BatchRoot V k)) fun u => J u.1) fun s =>
      (jobs s.1.1 s.2).compile.code (x s.1.1,x s.1.1,0,.inl s.1.2)) :
    Sample e fun i => (A i).real (fun j => (jobs i j).print O) (x i) (x i) 0 := by
  let R := BatchRoot V k
  let B := Σ r : Σ i, R i, J r.1
  let r := fun s : B => s.1.1
  let L := fun s : B => jobs s.1.1 s.2
  have E : PTree (ext (ext e R) fun u => J u.1) (fun s => (ext e J) ⟨r s,s.2⟩) :=
    PTree.self.fst.fst.node PTree.self.snd
  have draw := job_issue L ho (hp.pull (fun s : B => ⟨r s,s.2⟩) E)
    (hl.pull (fun s : B => ⟨r s,s.2⟩) E)
    (x := fun s => (x (r s),x (r s),0,.inl s.1.2)) hc
  have roots : PSpace e R := .arrow hv (.cube hk)
  exact (Sample.space roots).bind
    (Y := fun i => (A i).Listing (fun j => (jobs i j).print O))
    (ν := fun i r => (A i).issue (fun j => (jobs i j).print O) (x i,x i,0,.inl r))
    (Sample.pi (e := ext e R) (J := fun u => J u.1) (Y := fun u j => Str ((jobs u.1 j).print O).width) hj.weaken
      (μ := fun u j => ((jobs u.1 j).print O).issue (x u.1,x u.1,0,.inl u.2)) draw)

omit [∀ i, Fintype (V i)] [∀ i, Coded (V i)] in
theorem listing_space (hj : Listed e J)
    (hl : PTime (ext e J) fun u => (jobs u.1 u.2).p.length a₀) (O : Obf κ c₀ a₀) :
    PSpace e fun i => (A i).Listing (fun j => (jobs i j).print O) := by
  have pkg := (PSpace.cube hl).prod (.cube hl)
  exact PSpace.pi hj (.cube (PTime.len pkg.idx))

theorem layout_issue (ho : ObfuscationWorks κ c₀ a₀ z O)
    (hv : Listed e V) (hj : Listed e J) (hk : PTime e k)
    (hp : PTime (ext e J) fun u => (jobs u.1 u.2).p)
    (hl : PTime (ext e J) fun u => (jobs u.1 u.2).p.length a₀)
    {x : ∀ i, I i}
    (hc : PTime (ext (ext e (BatchRoot V k)) fun u => J u.1) fun s =>
      (jobs s.1.1 s.2).compile.code (x s.1.1,x s.1.1,0,.inl s.1.2)) :
    Sample e fun i => ((A i).print (fun j => (jobs i j).print O)).issue (x i) := by
  have all := layout_real A jobs ho hv hj hk hp hl (x := x) hc
  have sp := listing_space A jobs hj hl O
  let T := fun i => (A i).Listing (fun j => (jobs i j).print O)
  exact all.map (Y := fun i => Str (len (T i)))
    (f := fun i => (ordered (X := T i) le_rfl).write)
    (write_time (sp.pull Sigma.fst PTree.self.fst) (PTime.len sp.idx).weaken
      (fun _ => le_rfl) PTime.var)

end CompactFE.Machine
