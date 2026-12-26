module
public import FE.TapeFits
public import FE.ControllerReduction
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Sampling the garbled table and assembling the visible rows for either
of the final two tests. The program randomness comes after these draws. -/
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
abbrev Chosen (u : ℕ) (sel : Bool) (i : Index) := Active i.2 (k u sel i)
abbrev Selected (u : ℕ) (sel : Bool) (i : Index) := BitsOut × Chosen u sel i
variable {j : ∀ i, Str (p i).1} {f : ∀ i, Query (p i).2}
    {y r : ∀ i, Chosen u sel (p i)} {a : ∀ i, Str (p i).2}
    {z : ∀ i, Selected u sel (p i)} {g : ∀ i, SheetInput u sel (p i)}
    {pair : ∀ i, Pair (p i).2} {pad : ∀ i, Pads (p i).2 (k u sel (p i)) (q i)}

theorem chosen_space (hp : PTime e p) (u : ℕ) (sel : Bool) :
    PSpace e fun i => Chosen u sel (p i) :=
  .arrow (.fin hp.snd) (.prod (.const F2) (.cube (Machine.long (dims hp u sel).2)))

theorem tables_time (h : D.Samplers) (hp : PTime e p) (hf : PTime e f) :
    Sample e fun i => (D.testCode O (p i) 0 0).tables (f i) := by
  have K := Machine.long (dims hp u sel).2
  have spc := tape_space hp.snd hf K
  have R := (Sample.space spc).map (Y := fun _ => BitsOut)
    (f := fun _ => store) (store_time (tape_space hp.snd.weaken hf.weaken K.weaken) PTime.var)
  exact R.map (Y := fun i => SheetInput u sel (p i))
    (f := fun i => ((D.family O).code (p i)).garble (f i))
    (D.garble_time O h hp.weaken hf.weaken PTime.var)

theorem post_time (h : D.Samplers) (prt : PPT (D.puncturedKey O)) (hp : PTime e p)
    (hf : PTime e f) (hj : PTime e j) (hx : PTime e x) (ht : PTime e t) (hg : PTime e g) :
    Sample e (fun i => ((D.family O).code (p i)).post (x i) (t i) (j i) (f i) (g i)) := by
  obtain ⟨S,L⟩ := dims hp u sel
  let T := fun i => Str (k u sel (p i))
  have K := Machine.long L
  have B := (PTime.const 2).mulNat (Machine.short S)
  have tree := doubles (e := ext e T) (D := fun z => D.long (p z.1))
    L.weaken (fun z => lp u sel _) (fun z => h.long _)
  have Y := cut_time K.weaken tree B.weaken (PTime.var (e := e) (ι := T)) ht.weaken
  exact Sample.given (Y := fun i => Key (p i)) K
    (ν := fun i s => ((D.family O).code (p i)).answer (x i) (j i) (f i)
      (cut (D.core (p i)).G s (t i)) (g i))
    (D.answer_time O prt hp.weaken hf.weaken hj.weaken hx.weaken Y hg.weaken)

theorem visible_time (h : D.Samplers) (hp : PTime e p) (hj : PTime e j) (hy : PTime e y)
    (hz : PTime e z) (hr : PTime e r) :
    PTime e fun i => visible (D.core (p i)).mask (j i) (y i) (z i) (r i) := by
  have L := (dims hp u sel).2
  have K := Machine.long L
  have N := hp.snd
  have M := mask_time (e := ext e (fun i => Fin (p i).2)) (D := fun a => D.long (p a.1))
    (r := fun a => (y a.1 a.2).2) (j := fun a => j a.1)
    L.weaken (fun a => lp u sel _) (fun a => h.long _) hy.unlam.snd hp.fst.weaken hj.weaken
  unfold visible joinRows Core.mask
  polytime

end CompactFE.Dynamic.Construction
