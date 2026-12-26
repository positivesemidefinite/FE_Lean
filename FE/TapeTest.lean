module
public import FE.TapeLaw
@[expose] public section
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs PairMachine MonitorMachine Concrete Filter
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1750000
variable {κ c₀ a₀ u : ℕ} {sel : Bool} {ρ : ℝ}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)
variable {α : Type} {e : α → Complexity.Tree} {p : α → Index} {q w : α → ℕ}
    {x : ∀ i, Branches u sel (p i)} {J : ∀ i, IDs (q i) (p i).1}
    {t : ∀ i, Str (b u (p i))} {m : ∀ i, PublicMatrix (shortDim u (p i))}
    {v : ∀ i, Bundle (p i).2 (k u sel (p i))}
    {step : ∀ i, Step (p i).2 (w i)} {bit : α → Bool}
open AnyInput
variable {fuel : α → ℕ} {st : ∀ i, Str (w i)} {old : ∀ i, Option (Pair (p i).2)}
    {log : ∀ i, History (q i) (w i)} {a : ∀ i, Fin (q i+1)} {j : ∀ i, Str (p i).1}
    {f : ∀ i, Query (p i).2}

def tapeScore (i : Index) (Q W : ℕ) (step : Step i.2 W) (bit : Bool)
    (g : Branches u sel i) (V : Bundle i.2 (k u sel i)) (t : Str (b u i))
    (J : IDs Q i.1) (fuel : ℕ) (st : Str W) (old : Option (Pair i.2))
    (log : History Q W) (a : Fin (Q+1)) (j : Str i.1) (f : Query i.2)
    (y : Branches u sel i × TapeFor f (k u sel i)) :=
  (D.tapeLaw O i Q W step bit g V t J fuel st old log a j f y).pr (· = 1)

theorem tape_test (h : D.Samplers) (printer : PPT (D.puncturedKey O))
    (hp : PTime e p) (hq : PTime e q) (hw : PTime e w) (hb : PTime e bit)
    (hx : PTime e x) (hv : PTime e v) (ht : PTime e t) (hJ : PTime e J) (hl : PTime e fuel)
    (hs : PTime e st) (ho : PTime e old) (hg : PTime e log) (ha : PTime e a)
    (hj : PTime e j) (hf : PTime e f) (hstep : ∀ i, HasCirc (step i) (q i)) :
    ∃ B, PBound e B ∧ ∀ i, Testable (B i) (D.tapeScore O (p i) (q i) (w i) (step i)
      (bit i) (x i) (v i) (t i) (J i) (fuel i) (st i) (old i) (log i) (a i) (j i) (f i)) := by
  obtain ⟨d,hd,he,H⟩ := step_advice hp.snd hw hq.pbound hstep
  have P := hp.pull id he
  let X := fun i => Branches u sel (p i) × TapeFor (f i) (k u sel (p i))
  have spc : PSpace d X := .prod (branch_space P u sel)
    (tape_space P.snd (hf.pull id he) (Machine.long (dims P u sel).2))
  let μ := fun i => D.tapeLaw O (p i) (q i) (w i) (step i) (bit i)
      (x i) (v i) (t i) (J i) (fuel i) (st i) (old i) (log i) (a i) (j i) (f i)
  have gen : Sample (ext d X) (fun z => μ z.1 z.2) :=
    D.tapeLaw_time O h printer P.weaken (hq.pull id he).weaken (hw.pull id he).weaken
      (hb.pull id he).weaken (hx.pull id he).weaken (hv.pull id he).weaken (ht.pull id he).weaken
      (hJ.pull id he).weaken (hl.pull id he).weaken (hs.pull id he).weaken (ho.pull id he).weaken
      (hg.pull id he).weaken (ha.pull id he).weaken (extend_step H) (hj.pull id he).weaken
      (hf.pull id he).weaken PTime.var
  obtain ⟨c,C⟩ := samplable_tests (μ := μ) spc gen
  exact ⟨_,(hd.add (.const 1)).pow c,C⟩

end CompactFE.Dynamic.Construction
