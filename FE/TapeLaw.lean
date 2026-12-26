module
public import FE.SharedBudget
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

def tapeRun (i : Index) (Q W : ℕ) (step : Step i.2 W) (bit : Bool)
    (g : Branches u sel i) (V : Bundle i.2 (k u sel i)) (t : Str (b u i))
    (J : IDs Q i.1) (fuel : ℕ) (st : Str W) (old : Option (Pair i.2))
    (log : History Q W) (a : Fin (Q+1)) (key : Key i) :=
  MonitorMachine.simulate step (fun y => buffer W (t,chooseRows (outer V) (side bit y)))
    (D.newReply O i W g V t J) fuel (MonitorMachine.start old log a st (buffer W key))

theorem tapeRun_time (h : D.Samplers) (printer : PPT (D.puncturedKey O))
    (hp : PTime e p) (hq : PTime e q) (hw : PTime e w) (hb : PTime e bit)
    (hx : PTime e x) (hv : PTime e v) (ht : PTime e t) (hJ : PTime e J) (hl : PTime e fuel)
    (hs : PTime e st) (ho : PTime e old) (hg : PTime e log) (ha : PTime e a)
    (H : StepTime e step) {key : ∀ i, Key (p i)} (hk : PTime e key) :
    Sample e fun i => D.tapeRun O (p i) (q i) (w i) (step i) (bit i)
      (x i) (v i) (t i) (J i) (fuel i) (st i) (old i) (log i) (a i) (key i) := by
  have sm := Parser.buffer_time hw hk
  let init := fun i => MonitorMachine.start (old i) (log i) (a i) (st i) (buffer (w i) (key i))
  have startTime : PTime e init :=
    PTime.none.pair (ho.pair (hg.pair (ha.pair (hs.pair sm))))
  exact simulate_time hp.snd hw hq (newChallenge_time hp hw hv ht hb) startTime H
    (D.new_reply_time O h printer hp hq hw hx hv ht hJ) hl

def tapeLaw (i : Index) (Q W : ℕ) (step : Step i.2 W) (bit : Bool)
    (g : Branches u sel i) (V : Bundle i.2 (k u sel i)) (t : Str (b u i))
    (J : IDs Q i.1) (fuel : ℕ) (st : Str W) (old : Option (Pair i.2))
    (log : History Q W) (a : Fin (Q+1)) (j : Str i.1) (f : Query i.2)
    (y : Branches u sel i × TapeFor f (k u sel i)) :=
  (((D.family O).code i).after g V j f (y.1,store y.2)).bind
    (D.tapeRun O i Q W step bit g V t J fuel st old log a)

theorem tapeLaw_time (h : D.Samplers) (printer : PPT (D.puncturedKey O))
    (hp : PTime e p) (hq : PTime e q) (hw : PTime e w) (hb : PTime e bit)
    (hx : PTime e x) (hv : PTime e v) (ht : PTime e t) (hJ : PTime e J) (hl : PTime e fuel)
    (hs : PTime e st) (ho : PTime e old) (hg : PTime e log) (ha : PTime e a)
    (H : StepTime e step) (hj : PTime e j) (hf : PTime e f)
    {y : ∀ i, Branches u sel (p i) × TapeFor (f i) (k u sel (p i))} (hy : PTime e y) :
    Sample e fun i => D.tapeLaw O (p i) (q i) (w i) (step i) (bit i)
      (x i) (v i) (t i) (J i) (fuel i) (st i) (old i) (log i) (a i) (j i) (f i) (y i) := by
  have tape := tape_space hp.snd hf (Machine.long (dims hp u sel).2)
  have draw := D.after_time O h printer hp hf hj hx hy.fst hv (store_time tape hy.snd)
  exact draw.bind (Y := fun _ => F2)
    (ν := fun i => D.tapeRun O (p i) (q i) (w i) (step i) (bit i)
      (x i) (v i) (t i) (J i) (fuel i) (st i) (old i) (log i) (a i))
    (D.tapeRun_time O h printer hp.weaken hq.weaken hw.weaken hb.weaken hx.weaken hv.weaken
      ht.weaken hJ.weaken hl.weaken hs.weaken ho.weaken hg.weaken ha.weaken (extend_step H) PTime.var)

end CompactFE.Dynamic.Construction
