module
public import FE.WireTime
public import Shared.Complexity.PolyTime.Bridge
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Composition with an input-dependent coin count. A single bound on the
second draw is computed from the outer input. Only the required number
of coordinates is used, preserving the conditional law exactly. -/
noncomputable section
namespace CompactFE.Machine
open Complexity Cryptography Stretch
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1600000

variable {α β : Type} {e : α → Complexity.Tree} {d : β → Complexity.Tree}
    {X Y : α → Type} [∀ i, Coded (X i)] [∀ i, Coded (Y i)]

def Sample (e : α → Complexity.Tree) (μ : ∀ i, Law (X i)) : Prop :=
  ∃ (m : α → ℕ) (g : ∀ i, Str (m i) → X i), PTime e m ∧
    (PTime (ext e fun i => Str (m i)) fun p => g p.1 p.2) ∧ ∀ i, μ i = law (g i)

variable {μ : ∀ i, Law (X i)}
theorem sample_iff [Coded α] : Sample enc μ ↔ Samplable μ := by
  unfold Sample Samplable Efficient
  simp only [polyTime_iff_ptime]
  rfl

theorem Sample.pull (h : Sample e μ) (φ : β → α) (hφ : PTree d fun i => e (φ i)) :
    Sample d (fun i => μ (φ i)) := by
  obtain ⟨m,g,hm,hg,H⟩ := h
  exact ⟨fun i => m (φ i),fun i => g (φ i),hm.pull φ hφ,
    hg.pull (fun p : Σ i, Str (m (φ i)) => ⟨φ p.1,p.2⟩) (hφ.ext_map (fun i => Str (m i))),fun i => H _⟩

theorem Sample.map (h : Sample e μ) {f : ∀ i, X i → Y i}
    (hf : PTime (ext e X) fun p => f p.1 p.2) : Sample e (fun i => (μ i).map (f i)) := by
  obtain ⟨m,g,hm,hg,H⟩ := h
  exact ⟨m,fun i w => f i (g i w),hm,
    hf.pull (fun p : Σ i, Str (m i) => ⟨p.1,g p.1 p.2⟩) (ptree_ext.node hg),fun i => by simp only [H,law_map]⟩

theorem Sample.coins {m : α → ℕ} (hm : PTime e m) :
    Sample e (fun i => unif (Str (m i))) :=
  ⟨m,fun _ => id,hm,PTime.var,fun _ => rfl⟩

theorem Sample.given {m : α → ℕ} (hm : PTime e m)
    {ν : ∀ i, Str (m i) → Law (Y i)}
    (hν : Sample (ext e fun i => Str (m i)) (fun p => ν p.1 p.2)) :
    Sample e (fun i => (unif (Str (m i))).bind (ν i)) := by
  obtain ⟨n,g,hn,hg,H⟩ := hν
  obtain ⟨b,hb,hb'⟩ := hn.pbound.exists_forall_le (PSpace.cube hm).bounded
  obtain ⟨a,ha,ha'⟩ := hb.exists_ptime
  let U := fun i => Str (m i)
  let A := fun i => U i × Str (a i)
  let J := fun i => len (A i)
  have space : PSpace e A := .prod (.cube hm) (.cube ha)
  have hj : PTime e J := PTime.len space.idx
  let E := ext e fun i => Str (J i)
  let w := fun p : Σ i, Str (J i) => readWires (A p.1) le_rfl p.2
  have hw : PTime E w := wires_time (space.pull Sigma.fst ptree_ext) _ PTime.var
  let φ := fun p : Σ i, Str (J i) => (⟨p.1,(w p).1⟩ : Σ i, U i)
  have hp : PTree E (fun p => ext e U (φ p)) := ptree_ext.node hw.fst
  have fit (p : Σ i, U i) : len (Str (n p)) ≤ a p.1 := by
    simpa [Str] using (hb' p).trans (ha' p.1)
  let clip := fun (p : Σ i, U i) => readWires (Str (n p)) (fit p)
  have hc : PTime E (fun p => clip (φ p) (w p).2) :=
    wires_time (.cube (hn.pull φ hp)) (fun p => fit (φ p)) hw.snd
  let f : ∀ i, A i → Y i := fun i (z : A i) => g ⟨i,z.1⟩ (clip ⟨i,z.1⟩ z.2)
  refine ⟨J,fun i r => f i (readWires (A i) le_rfl r),hj,
    hg.pull (fun p => ⟨φ p,clip (φ p) (w p).2⟩) (hp.node hc),?_⟩
  intro i
  dsimp -failIfUnchanged only
  refine Eq.trans ?_ (law_comp (wires_uniform (A i) le_rfl) (f i)).symm
  refine Eq.trans ?_ (law_prod (f i)).symm
  apply congrArg (unif (Str (m i))).bind
  funext r
  exact (H ⟨i,r⟩).trans (law_comp (wires_uniform _ (fit ⟨i,r⟩)) (g ⟨i,r⟩)).symm

theorem Sample.bind (h : Sample e μ) {ν : ∀ i, X i → Law (Y i)}
    (hν : Sample (ext e X) (fun p => ν p.1 p.2)) :
    Sample e (fun i => (μ i).bind (ν i)) := by
  obtain ⟨m,g,hm,hg,H⟩ := h
  simp only [H,law_bind]
  exact Sample.given hm (ν := fun i r => ν i (g i r))
    (hν.pull (fun p : Σ i, Str (m i) => ⟨p.1,g p.1 p.2⟩) (ptree_ext.node hg))

end CompactFE.Machine
