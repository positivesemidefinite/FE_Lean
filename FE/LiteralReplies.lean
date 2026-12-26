module
public import FE.LiteralTime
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

def releaseOne (i : Index) (g : Branches u sel i) (t : Str (b u i))
    (y : Chosen u sel i) (j : Str i.1) (f : Query i.2) (z : Selected u sel i) :=
  (unif (Chosen u sel i)).bind fun r => ((D.family O).code i).post g t j f
    (visible (D.core i).mask j y z r)

theorem release_time (h : D.Samplers) (prt : PPT (D.puncturedKey O)) (hp : PTime e p)
    (hf : PTime e f) (hj : PTime e j) (hx : PTime e x) (ht : PTime e t)
    (hy : PTime e y) (hz : PTime e z) :
    Sample e (fun i => D.releaseOne O (p i) (x i) (t i) (y i) (j i) (f i) (z i)) := by
  let T := fun i => Chosen u sel (p i)
  have Z := D.visible_time h hp.weaken hj.weaken hy.weaken hz.weaken
    (show PTime (ext e T) (fun u => u.2) from PTime.var)
  exact (Sample.space (chosen_space hp u sel)).bind (Y := fun i => Key (p i))
    (ν := fun i r => ((D.family O).code (p i)).post (x i) (t i) (j i) (f i)
      (visible (D.core (p i)).mask (j i) (y i) (z i) r))
    (D.post_time O h prt hp.weaken hf.weaken hj.weaken hx.weaken ht.weaken Z)

def tableOne (i : Index) (g : Branches u sel i) (t : Str (b u i))
    (y : Chosen u sel i) (a : Str i.2) (j : Str i.1) (f : Query i.2) :=
  (Literals.selected (D.testCode O i 0 0).tables a f).bind (D.releaseOne O i g t y j f)

theorem table_time (h : D.Samplers) (prt : PPT (D.puncturedKey O)) (hp : PTime e p)
    (hf : PTime e f) (hj : PTime e j) (hx : PTime e x) (ht : PTime e t)
    (hy : PTime e y) (ha : PTime e a) :
    Sample e (fun i => D.tableOne O (p i) (x i) (t i) (y i) (a i) (j i) (f i)) := by
  have n := hp.snd
  have draw := (D.tables_time O h hp hf).map (Y := fun i => Selected u sel (p i))
    (f := fun i v => (v.1,chooseRows v.2 (a i))) (by unfold chooseRows; ptime)
  exact draw.bind (Y := fun i => Key (p i))
    (ν := fun i => D.releaseOne O (p i) (x i) (t i) (y i) (j i) (f i))
    (D.release_time O h prt hp.weaken hf.weaken hj.weaken hx.weaken ht.weaken hy.weaken PTime.var)

def hiddenRow {n k : ℕ} (a : Str n) (z : Rows n k) (r : Active n k) : Active n k :=
  fun b => z b (a b + 1) + r b

def maskOne (i : Index) (g : Branches u sel i) (t : Str (b u i))
    (y : Chosen u sel i) (a : Str i.2) (j : Str i.1) (r : Chosen u sel i) (f : Query i.2) :=
  ((D.testCode O i 0 0).tables f).bind fun z => ((D.family O).code i).post g t j f
    (visible (D.core i).mask j y (z.1,chooseRows z.2 a) (hiddenRow a z.2 r))

theorem mask_one_time (h : D.Samplers) (prt : PPT (D.puncturedKey O)) (hp : PTime e p)
    (hf : PTime e f) (hj : PTime e j) (hx : PTime e x) (ht : PTime e t)
    (hy : PTime e y) (ha : PTime e a) (hr : PTime e r) :
    Sample e (fun i => D.maskOne O (p i) (x i) (t i) (y i) (a i) (j i) (r i) (f i)) := by
  let T := fun i => SheetInput u sel (p i)
  have Z : PTime (ext e T) (fun u => u.2) := PTime.var
  have n := hp.snd
  have K := Machine.long (dims hp u sel).2
  have onRow : PTime (ext e T) (fun u => (u.2.1,chooseRows u.2.2 (a u.1))) := by
    unfold chooseRows; ptime
  have offRow : PTime (ext e T) (fun u => hiddenRow (a u.1) u.2.2 (r u.1)) := by
    unfold hiddenRow
    polytime
  have V := D.visible_time h hp.weaken hj.weaken hy.weaken onRow offRow
  exact (D.tables_time O h hp hf).bind (Y := fun i => Key (p i))
    (ν := fun i z => ((D.family O).code (p i)).post (x i) (t i) (j i) (f i)
      (visible (D.core (p i)).mask (j i) (y i) (z.1,chooseRows z.2 (a i))
        (hiddenRow (a i) z.2 (r i))))
    (D.post_time O h prt hp.weaken hf.weaken hj.weaken hx.weaken ht.weaken V)

end CompactFE.Dynamic.Construction
