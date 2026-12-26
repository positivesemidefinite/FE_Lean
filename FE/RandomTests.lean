module
public import FE.RandomTime
public import FE.Dialogue
public import Shared.Complexity.PolyTime.Machine.Circuit
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Uniform randomized computations with advice give distributions on
bounded deterministic tests. Even if the algorithm's number of coins
depends on its tested input, the distribution on tests does not. -/
noncomputable section
namespace CompactFE.Machine
open Complexity Cryptography Stretch
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
variable {α : Type} {e : α → Complexity.Tree} {X Y : α → Type}
    [∀ i, Coded (X i)]
    [∀ i, Coded (Y i)]

theorem fixed_coins (hx : Bounded e X)
    {μ : ∀ i, X i → Law (Y i)} (h : Sample (ext e X) fun p => μ p.1 p.2) :
    ∃ (m : α → ℕ) (f : ∀ i, X i × Str (m i) → Y i), PTime e m ∧
      (PTime (ext e fun i => X i × Str (m i)) fun p => f p.1 p.2) ∧
      ∀ i x, μ i x = law fun r => f i (x,r) := by
  obtain ⟨n,g,hn,hg,H⟩ := h
  obtain ⟨b,hb,hb'⟩ := hn.pbound.exists_forall_le hx
  obtain ⟨m,hm,hm'⟩ := hb.exists_ptime
  let Z := fun i => X i × Str (m i)
  let A := Σ i, Z i
  let E := ext e Z
  let φ := fun p : A => (⟨p.1,p.2.1⟩ : Σ i, X i)
  have hp : PTree E (fun p => ext e X (φ p)) := PTree.self.fst.node PTree.self.snd.fst
  have fit (p : Σ i, X i) : len (Str (n p)) ≤ m p.1 := by
    simpa [Str] using (hb' p).trans (hm' p.1)
  let clip := fun p : Σ i, X i => readWires (Str (n p)) (fit p)
  let f : ∀ i, Z i → Y i := fun i z => g ⟨i,z.1⟩ (clip ⟨i,z.1⟩ z.2)
  have hc : PTime E (fun p => clip (φ p) p.2.2) :=
    wires_time (.cube (hn.pull φ hp)) (fun p => fit (φ p)) (x := fun p => p.2.2) PTree.self.snd.snd
  have hf : PTime E (fun p => f p.1 p.2) :=
    hg.pull (fun p : A => ⟨φ p,clip (φ p) p.2.2⟩) (hp.node hc)
  exact ⟨m,f,hm,hf,fun i x =>
    (H ⟨i,x⟩).trans (law_comp (wires_uniform _ (fit ⟨i,x⟩)) (g ⟨i,x⟩)).symm⟩

variable [∀ i, Bits (X i)] [∀ i, Coded (Idx (X i))] [∀ i, Bits (Y i)] [∀ i, Coded (Idx (Y i))]
    [∀ i, AddCommGroup (X i)] [∀ i, LinearBits (X i)]

theorem random_circuits (hx : PSpace e X) (hy : PSpace e Y)
    {μ : ∀ i, X i → Law (Y i)} (h : Sample (ext e X) fun p => μ p.1 p.2) :
    ∃ s, PBound e s ∧ ∀ i, HasRandomCirc (μ i) (s i) := by
  obtain ⟨m,f,hm,hf,H⟩ := fixed_coins (μ := μ) hx.bounded h
  obtain ⟨s,hs,sz⟩ := PTime.hasCirc (f := f) hf (hx.prod (.cube hm)) hy
  exact ⟨_,hs.add hm.pbound,fun i => ⟨m i,Nat.le_add_left _ _,f i,(sz i).mono (Nat.le_add_right _ _),H i⟩⟩

theorem random_test {V : Type} [Bits V] {μ : V → Law F2} {s : ℕ}
    (h : HasRandomCirc μ s) : Testable s (fun x => (μ x).pr (· = 1)) := by
  obtain ⟨m,_,f,hf,H⟩ := h
  let t (r : Str m) : {g : V → F2 // HasCirc g s} :=
    ⟨fun x => f (x,r),hf.comp_proj (IsProj.id.prodMk (IsProj.const r))⟩
  refine ⟨law t,fun x => ?_⟩
  dsimp -failIfUnchanged only
  rw [H]
  rfl

theorem samplable_tests (hx : PSpace e X) {μ : ∀ i, X i → Law F2}
    (h : Sample (ext e X) fun p => μ p.1 p.2) :
    ∃ c : ℕ, ∀ i, Testable (((e i).size+1)^c) (fun x => (μ i x).pr (· = 1)) := by
  obtain ⟨s,⟨c,hc⟩,C⟩ := random_circuits (μ := μ) hx (.const F2) h
  refine ⟨c,fun i => random_test ?_⟩
  obtain ⟨m,le,f,hf,H⟩ := C i
  exact ⟨m,le.trans (hc i),f,hf.mono (hc i),H⟩

end CompactFE.Machine
