module
public import FE.BeforeLaw
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Generating the entire first test by independent draws. All calls to
the reader see the same master seed and the same public program. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs PairMachine
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
variable {κ c₀ a₀ u : ℕ} {sel : Bool}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)
variable {α : Type} {e : α → Complexity.Tree} {p : α → Index} {q w : α → ℕ}
    {r : ∀ i, Str (k u sel (p i))} {t : ∀ i, Str (b u (p i))}
    {m : ∀ i, PublicMatrix (shortDim u (p i))}
    {step : ∀ i, Step (p i).2 (w i)} {bit : α → Bool}

theorem extend_step {n : α → ℕ} {st : ∀ i, Step (n i) (w i)}
    {X : α → Type} [∀ i, Coded (X i)] (h : StepTime e st) :
    StepTime (ext e X) (fun z => st z.1) :=
  h.pull (fun z : Σ a : Σ i, X i, Str (w a.1) × Str (w a.1) => ⟨z.1.1,z.2⟩)
    (PTree.self.fst.fst.node PTree.self.snd)

def directLaw (i : Index) (Q : ℕ) {W : ℕ} (st : Step i.2 W) (sideBit : Bool)
    (M : PublicMatrix (shortDim u i)) (tag : Str (b u i)) :=
  (unif (Str (k u sel i))).bind fun s => (D.printPublic O i (M,s)).bind fun z =>
    (unif (IDs Q i.1)).bind fun ids => D.beforeLaw O i Q st sideBit M s tag ids z

theorem directLaw_eq (i : Index) (Q : ℕ) {W : ℕ} (st : Step i.2 W) (sideBit : Bool)
    (M : PublicMatrix (shortDim u i)) (tag : Str (b u i)) :
    (D.directLaw O i Q st sideBit M tag).pr (· = 1) =
      ((D.family O).code i).direct (D.controller O i Q st) sideBit Q (M,tag) := by
  simp only [directLaw,Law.pr_bind,beforeLaw_eq]
  rfl

theorem ids_time (h : D.Samplers) (printer : PPT (D.printReader O))
    (hp : PTime e p) (hq : PTime e q) (hw : PTime e w)
    (hm : PTime e m) (hr : PTime e r) (ht : PTime e t) (hb : PTime e bit)
    (hs : StepTime e step) {z : ∀ i, Str ((D.family O).width (p i))} (hz : PTime e z) :
    Sample e (fun i => (unif (IDs (q i) (p i).1)).bind fun ids =>
      D.beforeLaw O (p i) (q i) (step i) (bit i) (m i) (r i) (t i) ids (z i)) := by
  let I := fun i => IDs (q i) (p i).1
  have si : PSpace e I := .arrow (.fin hq) (.cube hp.fst)
  exact (Sample.space si).bind (Y := fun _ => F2)
    (ν := fun i ids => D.beforeLaw O (p i) (q i) (step i) (bit i) (m i) (r i) (t i) ids (z i))
    (D.beforeLaw_time O h printer hp.weaken hq.weaken hw.weaken hm.weaken hr.weaken
      ht.weaken PTime.var hb.weaken (extend_step hs) hz.weaken)

theorem public_draw_time (h : D.Samplers) (printer : PPT (D.printReader O))
    (pub : PPT (D.printPublic O)) (hp : PTime e p) (hq : PTime e q) (hw : PTime e w)
    (hm : PTime e m) (hr : PTime e r) (ht : PTime e t) (hb : PTime e bit)
    (hs : StepTime e step) :
    Sample e (fun i => (D.printPublic O (p i) (m i,r i)).bind fun z =>
      (unif (IDs (q i) (p i).1)).bind fun ids =>
        D.beforeLaw O (p i) (q i) (step i) (bit i) (m i) (r i) (t i) ids z) := by
  have draw := (sample_iff.2 pub).pull (fun i => ⟨p i,m i,r i⟩) (PTree.node hp (hm.pair hr))
  exact draw.bind (Y := fun _ => F2)
    (ν := fun i z => (unif (IDs (q i) (p i).1)).bind fun ids =>
      D.beforeLaw O (p i) (q i) (step i) (bit i) (m i) (r i) (t i) ids z)
    (D.ids_time O h printer hp.weaken hq.weaken hw.weaken hm.weaken hr.weaken
      ht.weaken hb.weaken (extend_step hs) PTime.var)

theorem directLaw_time (h : D.Samplers) (printer : PPT (D.printReader O))
    (pub : PPT (D.printPublic O)) (hp : PTime e p) (hq : PTime e q) (hw : PTime e w)
    (hm : PTime e m) (ht : PTime e t) (hb : PTime e bit) (hs : StepTime e step) :
    Sample e (fun i => D.directLaw O (p i) (q i) (step i) (bit i) (m i) (t i)) :=
  Sample.given (Y := fun _ => F2) (Machine.long (dims hp u sel).2)
    (ν := fun i s => (D.printPublic O (p i) (m i,s)).bind fun z =>
      (unif (IDs (q i) (p i).1)).bind fun ids =>
        D.beforeLaw O (p i) (q i) (step i) (bit i) (m i) s (t i) ids z)
    (D.public_draw_time O h printer pub hp.weaken hq.weaken hw.weaken hm.weaken PTime.var
      ht.weaken hb.weaken (extend_step hs))

end CompactFE.Dynamic.Construction
