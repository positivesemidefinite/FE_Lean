module
public import FE.TableLaw
public import FE.MaskTest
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
open AnyInput Dialogue Local
variable {j : ∀ i, Str (p i).1} {f : ∀ i, Query (p i).2}
    {y r : ∀ i, Chosen u sel (p i)} {a : ∀ i, Str (p i).2}
    {z : ∀ i, Selected u sel (p i)} {g : ∀ i, SheetInput u sel (p i)}
    {pair : ∀ i, Pair (p i).2} {pad : ∀ i, Pads (p i).2 (k u sel (p i)) (q i)}
variable {fuel : α → ℕ} {st : ∀ i, Str (w i)} {seen : α → Bool} {c : ∀ i, Fin (q i+1)}

def tableScore (i : Index) (Q W : ℕ) (step : Step i.2 W) (pair : Pair i.2)
    (g : Branches u sel i) (t : Str (b u i)) (y : Chosen u sel i) (a : Str i.2)
    (J : IDs Q i.1) (fuel : ℕ) (st : Str W) (seen : Bool) (c : Fin (Q+1))
    (j : Str i.1) (f : Query i.2) (z : TableInput u sel i f) :=
  (D.tableLaw O i Q W step pair g t y a J fuel st seen c j f z).pr (· = 1)

theorem table_test (h : D.Samplers) (printer : PPT (D.puncturedKey O))
    (hp : PTime e p) (hq : PTime e q) (hw : PTime e w) (hv : PTime e pair)
    (hx : PTime e x) (ht : PTime e t) (hy : PTime e y) (ha : PTime e a) (hJ : PTime e J)
    (hl : PTime e fuel) (hs : PTime e st) (ho : PTime e seen) (hc : PTime e c)
    (hj : PTime e j) (hf : PTime e f) (hstep : ∀ i, HasCirc (step i) (q i)) :
    ∃ B, PBound e B ∧ ∀ i, Testable (B i) (D.tableScore O (p i) (q i) (w i) (step i)
      (pair i) (x i) (t i) (y i) (a i) (J i) (fuel i) (st i) (seen i) (c i) (j i) (f i)) := by
  obtain ⟨d,hd,he,H⟩ := step_advice hp.snd hw hq.pbound hstep
  have P := hp.pull id he
  let X := fun i => TableInput u sel (p i) (f i)
  have spc : PSpace d X := .prod (sheet_space P.snd (hf.pull id he)
    (Machine.long (dims P u sel).2)) (chosen_space P u sel)
  let μ := fun i => D.tableLaw O (p i) (q i) (w i) (step i) (pair i)
      (x i) (t i) (y i) (a i) (J i) (fuel i) (st i) (seen i) (c i) (j i) (f i)
  have gen : Sample (ext d X) (fun u => μ u.1 u.2) :=
    D.tableLaw_time O h printer P.weaken (hq.pull id he).weaken (hw.pull id he).weaken
      (hv.pull id he).weaken (hx.pull id he).weaken (ht.pull id he).weaken (hy.pull id he).weaken
      (ha.pull id he).weaken (hJ.pull id he).weaken (hl.pull id he).weaken (hs.pull id he).weaken
      (ho.pull id he).weaken (hc.pull id he).weaken (extend_step H) (hj.pull id he).weaken
      (hf.pull id he).weaken PTime.var
  obtain ⟨d,C⟩ := samplable_tests (μ := μ) spc gen
  exact ⟨_,(hd.add (.const 1)).pow d,C⟩

end CompactFE.Dynamic.Construction
