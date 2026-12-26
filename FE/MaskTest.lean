module
public import FE.LiteralMatch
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

def maskScore (i : Index) (Q W : ℕ) (step : Step i.2 W) (msg : Str W)
    (g : Branches u sel i) (t : Str (b u i)) (y : Chosen u sel i) (a : Str i.2)
    (ids : IDs Q i.1) (v : Pair i.2) (P : Pads i.2 (k u sel i) Q) : ℝ :=
  (Dialogue.compile queryEval v (t,y) (interact step Q 0 msg) false Q).score
    fun c => D.maskOne O i g t y a (ids c) (transpose P c)

theorem mask_test (h : D.Samplers) (printer : PPT (D.puncturedKey O))
    (hp : PTime e p) (hq : PTime e q) (hw : PTime e w) (hx : PTime e x)
    (ht : PTime e t) (hy : PTime e y) (ha : PTime e a) (hj : PTime e J)
    (hv : PTime e pair) {msg : ∀ i, Str (w i)} (hm : PTime e msg)
    (hstep : ∀ i, HasCirc (step i) (q i)) :
    ∃ B, PBound e B ∧ ∀ i, Testable (B i) (D.maskScore O (p i) (q i) (w i) (step i)
      (msg i) (x i) (t i) (y i) (a i) (J i) (pair i)) := by
  let X := fun i => Pads (p i).2 (k u sel (p i)) (q i)
  have spc : PSpace e X := .arrow (.fin hp.snd)
    (.arrow (.fin hq) (.prod (.const F2) (.cube (Machine.long (dims hp u sel).2))))
  let R := fun i => D.maskReply O (p i) (w i) (x i) (t i) (y i) (a i) (J i)
  let keys := fun i (P : X i) c => D.maskOne O (p i) (x i) (t i) (y i) (a i)
    (J i c) (transpose P c)
  have H : ReplyTime (ext e X) (fun u => R u.1 u.2) :=
    D.mask_reply_time O h printer hp.weaken hq.weaken hw.weaken hx.weaken ht.weaken
      hy.weaken ha.weaken hj.weaken PTime.var
  exact PairMachine.fibre_tests (K := fun i => Key (p i)) (C := fun i => Cipher u sel (p i))
    (step := step) (v := fun i _ => pair i) (cipher := fun i _ => (t i,y i))
    (R := R) (keys := keys) (msg := fun i _ => msg i)
    spc hp.snd hw hq hq.pbound hstep hv.weaken (ht.pair hy).weaken hm.weaken H
    (fun i => D.maskMatches O (p i) (w i) (x i) (t i) (y i) (a i) (J i))

end CompactFE.Dynamic.Construction
