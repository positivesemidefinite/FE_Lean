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
variable {fuel : α → ℕ} {st : ∀ i, Str (w i)} {seen : α → Bool} {c : ∀ i, Fin (q i+1)}

def tableRun (i : Index) (Q W : ℕ) (step : Step i.2 W) (pair : Pair i.2)
    (g : Branches u sel i) (t : Str (b u i)) (y : Chosen u sel i) (a : Str i.2)
    (J : IDs Q i.1) (fuel : ℕ) (st : Str W) (seen : Bool) (c : Fin (Q+1)) (key : Key i) :=
  PairMachine.experiment step pair (buffer W (t,y)) (D.tableReply O i W g t y a J) fuel
    (live seen c st (buffer W key))

theorem tableRun_time (h : D.Samplers) (printer : PPT (D.puncturedKey O))
    (hp : PTime e p) (hq : PTime e q) (hw : PTime e w) (hv : PTime e pair)
    (hx : PTime e x) (ht : PTime e t) (hy : PTime e y) (ha : PTime e a) (hJ : PTime e J)
    (hl : PTime e fuel) (hs : PTime e st) (ho : PTime e seen) (hc : PTime e c)
    (H : StepTime e step) {key : ∀ i, Key (p i)} (hk : PTime e key) :
    Sample e fun i => D.tableRun O (p i) (q i) (w i) (step i) (pair i)
      (x i) (t i) (y i) (a i) (J i) (fuel i) (st i) (seen i) (c i) (key i) := by
  have sm := Parser.buffer_time hw hk
  let init := fun i => live (seen i) (c i) (st i) (buffer (w i) (key i))
  have startTime : PTime e init := PTime.none.pair (ho.pair (hc.pair (hs.pair sm)))
  exact experiment_time hq hp.snd hw hv (Parser.buffer_time hw (ht.pair hy)) startTime H
    (D.table_reply_time O h printer hp hq hw hx ht hy ha hJ) hl

abbrev TableInput (u : ℕ) (sel : Bool) (i : Index) (f : Query i.2) :=
  SheetFor f (k u sel i) × Chosen u sel i

def tableLaw (i : Index) (Q W : ℕ) (step : Step i.2 W) (pair : Pair i.2)
    (g : Branches u sel i) (t : Str (b u i)) (y : Chosen u sel i) (a : Str i.2)
    (J : IDs Q i.1) (fuel : ℕ) (st : Str W) (seen : Bool) (c : Fin (Q+1))
    (j : Str i.1) (f : Query i.2) (z : TableInput u sel i f) :=
  (D.releaseOne O i g t y j f (store z.1,z.2)).bind
    (D.tableRun O i Q W step pair g t y a J fuel st seen c)

theorem tableLaw_time (h : D.Samplers) (printer : PPT (D.puncturedKey O))
    (hp : PTime e p) (hq : PTime e q) (hw : PTime e w) (hv : PTime e pair)
    (hx : PTime e x) (ht : PTime e t) (hy : PTime e y) (ha : PTime e a) (hJ : PTime e J)
    (hl : PTime e fuel) (hs : PTime e st) (ho : PTime e seen) (hc : PTime e c)
    (H : StepTime e step) (hj : PTime e j) (hf : PTime e f)
    {z : ∀ i, TableInput u sel (p i) (f i)} (hz : PTime e z) :
    Sample e fun i => D.tableLaw O (p i) (q i) (w i) (step i) (pair i)
      (x i) (t i) (y i) (a i) (J i) (fuel i) (st i) (seen i) (c i) (j i) (f i) (z i) := by
  have sheet := sheet_space hp.snd hf (Machine.long (dims hp u sel).2)
  have draw := D.release_time O h printer hp hf hj hx ht hy ((store_time sheet hz.fst).pair hz.snd)
  exact draw.bind (Y := fun _ => F2)
    (ν := fun i => D.tableRun O (p i) (q i) (w i) (step i) (pair i)
      (x i) (t i) (y i) (a i) (J i) (fuel i) (st i) (seen i) (c i))
    (D.tableRun_time O h printer hp.weaken hq.weaken hw.weaken hv.weaken hx.weaken ht.weaken
      hy.weaken ha.weaken hJ.weaken hl.weaken hs.weaken ho.weaken hc.weaken (extend_step H) PTime.var)

end CompactFE.Dynamic.Construction
