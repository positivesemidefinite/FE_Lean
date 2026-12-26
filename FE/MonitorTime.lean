module
public import FE.MonitorMachine
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A bounded log lets the observer choose the pair after seeing any
number of answers within its clock. The query checks use the original
netlist evaluator, including its treatment of forward references. -/
noncomputable section
namespace CompactFE.MonitorMachine
open Target Complexity Cryptography Dialogue Machine PairMachine
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1500000
variable {α : Type} {e : α → Complexity.Tree} {q n w : α → ℕ}
    {old : ∀ i, Option (Pair (n i))} {a : ∀ i, Fin (q i+1)}
    {h : ∀ i, History (q i) (w i)}
    {step : ∀ i, Step (n i) (w i)} {R : ∀ i, RepliesAt (q i) (w i)}
    {reply : ∀ i, Pair (n i) → Str (w i)} {x : ∀ i, State (n i) (q i) (w i)}

theorem valid_time (hn : PTime e n) (hw : PTime e w) (hq : PTime e q)
    (hh : PTime e h) (ha : PTime e a) {v : ∀ i, Pair (n i)} (hv : PTime e v) :
    PDec e (fun i => valid (h i) (a i) (v i)) := by
  unfold valid
  refine PDec.all (.fin (hq.addNat (.const 1))) ?_
  have chk := check_time hn.weaken hw.weaken hv.weaken hh.unlam
  ptime

theorem test_time (hn : PTime e n) (hw : PTime e w) (hq : PTime e q)
    (hh : PTime e h) (ha : PTime e a) (ho : PTime e old) :
    PTime e (fun i => testOld (h i) (a i) (old i)) :=
  (ho.optionMap (f := fun i v => decide (valid (h i) (a i) v))
    (PTime.decide (valid_time hn.weaken hw.weaken hq.weaken hh.weaken ha.weaken PTime.var))).optionGetD
      (.const false)

theorem state_bound (hn : PTime e n) (hw : PTime e w) (hq : PTime e q) :
    Bounded e fun i => State (n i) (q i) (w i) := by
  have I := Listed.fin (hq.addNat (.const 1))
  have N := PSpace.cube hn
  have W := PSpace.cube hw
  exact .prod (.const (Option Bool)) (.prod (.option (N.prod N).bounded)
    (.prod (PSpace.arrow I W).bounded (.prod I.bounded (.prod W.bounded W.bounded))))

theorem advance_time (hn : PTime e n) (hw : PTime e w) (hq : PTime e q)
    (hx : PTime e x) (hz : PTime e fun i => step i (x i).2.2.2.2)
    (hc : PTime e fun i => reply i (step i (x i).2.2.2.2).2.2.2.2)
    {ans : ∀ i, Str (w i)} (ha : PTime e ans) :
    PTime e fun i => advance (step i) (reply i) (x i) (ans i) := by
  have allowed := test_time hn hw hq hx.snd.snd.fst hx.snd.snd.snd.fst hx.snd.fst
  have req := Parser.request_time hn hw hz.snd.snd.snd.fst
  unfold advance start finish dec
  ptime

abbrev ChallengeTime (e : α → Complexity.Tree) (reply : ∀ i, Pair (n i) → Str (w i)) :=
  PTime (ext e fun i => Pair (n i)) fun p => reply p.1 p.2

theorem one_time (hn : PTime e n) (hw : PTime e w) (hq : PTime e q)
    (hc : ChallengeTime e reply) (hx : PTime e x) (ht : StepTime e step) (hr : ReplyTime e R) :
    Sample e (fun i => tick (step i) (reply i) (R i) (x i)) := by
  have hz : PTime e (fun i => step i (x i).2.2.2.2) :=
    ht.pull (fun i => ⟨i,(x i).2.2.2.2⟩) hx.snd.snd.snd.snd.ptree_ext
  have resp := hc.pull (fun i => ⟨i,(step i (x i).2.2.2.2).2.2.2.2⟩)
    hz.snd.snd.snd.snd.ptree_ext
  have draw := hr.pull (fun i => ⟨i,(x i).2.2.2.1,(step i (x i).2.2.2.2).2.2.2.1⟩)
    (hx.snd.snd.snd.fst.pair hz.snd.snd.snd.fst).ptree_ext
  exact draw.map (Y := fun i => State (n i) (q i) (w i))
    (f := fun i => advance (step i) (reply i) (x i))
    (advance_time (step := fun p : Σ i, Str (w i) => step p.1) (reply := fun p => reply p.1)
      hn.weaken hw.weaken hq.weaken hx.weaken hz.weaken resp.weaken PTime.var)

def output {u m b : ℕ} (x : State m u b) : F2 := if x.1 = some true then 1 else 0
def simulate {u m b : ℕ} (step : Step m b) (reply : Pair m → Str b)
    (R : RepliesAt u b) (fuel : ℕ) (x : State m u b) :=
  (ticks (tick step reply R) fuel x).map output

theorem simulate_time (hn : PTime e n) (hw : PTime e w) (hq : PTime e q)
    (hc : ChallengeTime e reply) (hx : PTime e x) (ht : StepTime e step) (hr : ReplyTime e R)
    {fuel : α → ℕ} (hf : PTime e fuel) :
    Sample e (fun i => simulate (step i) (reply i) (R i) (fuel i) (x i)) := by
  let Z := fun i => State (n i) (q i) (w i)
  have st : StepTime (ext e Z) (fun p => step p.1) :=
    ht.pull (fun p : Σ z : Σ i, Z i, Str (w z.1) × Str (w z.1) => ⟨p.1.1,p.2⟩)
      (PTree.self.fst.fst.node PTree.self.snd)
  have key : ReplyTime (ext e Z) (fun p => R p.1) :=
    hr.pull (fun p : Σ z : Σ i, Z i, Fin (q z.1+1) × Str (w z.1) => ⟨p.1.1,p.2⟩)
      (PTree.self.fst.fst.node PTree.self.snd)
  have ch : ChallengeTime (ext e Z) (fun p => reply p.1) :=
    hc.pull (fun p : Σ z : Σ i, Z i, Pair (n z.1) => ⟨p.1.1,p.2⟩)
      (PTree.self.fst.fst.node PTree.self.snd)
  have sim := sample_ticks (MonitorMachine.state_bound hn hw hq) hf hx
    (step := fun i => tick (step i) (reply i) (R i))
    (one_time (x := fun p => p.2) hn.weaken hw.weaken hq.weaken ch PTime.var st key)
  refine sim.map (Y := fun _ => F2) (f := fun _ => output) ?_
  unfold output
  ptime

end CompactFE.MonitorMachine
