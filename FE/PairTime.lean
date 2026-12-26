module
public import FE.PairMachine
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Uniform implementation of each tick and of the complete fixed-pair
test, for any computed step function and padded reply sampler. -/
noncomputable section
namespace CompactFE.PairMachine
open Target Complexity Cryptography Dialogue Machine
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
variable {α : Type} {e : α → Complexity.Tree} {q n w : α → ℕ}
    {v : ∀ i, Pair (n i)} {ct : ∀ i, Str (w i)}
    {step : ∀ i, Step (n i) (w i)} {R : ∀ i, RepliesAt (q i) (w i)}
    {x : ∀ i, Memory (q i) (w i)}

theorem check_time (hn : PTime e n) (hw : PTime e w) (hv : PTime e v)
    {r : ∀ i, Str (w i)} (hr : PTime e r) : PTime e (fun i => check (v i) (r i)) := by
  let Q := fun i => Query (n i)
  have f : PTime (ext e Q) (fun p => p.2) := PTime.var
  have a := Parser.eval_time (n := fun p : Σ i, Q i => n p.1) f hv.fst.weaken
  have b := Parser.eval_time (n := fun p : Σ i, Q i => n p.1) f hv.snd.weaken
  exact ((Parser.request_time hn hw hr).optionMap
    (f := fun i f => decide (Allowed queryEval f (v i))) (PTime.decide (PDec.eq a b))).optionGetD (.const false)

theorem memory_bound (hq : PTime e q) (hw : PTime e w) :
    Bounded e fun i => Memory (q i) (w i) :=
  .prod (.const (Option Bool)) (.prod (.const Bool) (.prod
    (Listed.fin (hq.addNat (.const 1))).bounded (.prod (PSpace.cube hw).bounded (PSpace.cube hw).bounded)))

theorem move_time (hn : PTime e n) (hw : PTime e w) (hv : PTime e v)
    (hc : PTime e ct) (hx : PTime e x)
    (hz : PTime e fun i => step i (x i).2.2.2)
    {ans : ∀ i, Str (w i)} (ha : PTime e ans) :
    PTime e fun i => move (step i) (v i) (ct i) (x i) (ans i) := by
  have H := check_time hn hw hv hz.snd.snd.snd.fst
  unfold move live dec stop
  ptime

abbrev StepTime (e : α → Complexity.Tree) (step : ∀ i, Step (n i) (w i)) :=
  PTime (ext e fun i => Str (w i) × Str (w i)) fun p => step p.1 p.2
abbrev ReplyTime (e : α → Complexity.Tree) (R : ∀ i, RepliesAt (q i) (w i)) :=
  Sample (ext e fun i => Fin (q i+1) × Str (w i)) fun p => R p.1 p.2.1 p.2.2

theorem tick_time (hn : PTime e n) (hw : PTime e w) (hv : PTime e v)
    (hc : PTime e ct) (hx : PTime e x) (ht : StepTime e step) (hr : ReplyTime e R) :
    Sample e (fun i => transition (step i) (v i) (ct i) (R i) (x i)) := by
  have hz : PTime e (fun i => step i (x i).2.2.2) :=
    ht.pull (fun i => ⟨i,(x i).2.2.2⟩) hx.snd.snd.snd.ptree_ext
  have draw := hr.pull (fun i => ⟨i,(x i).2.2.1,(step i (x i).2.2.2).2.2.2.1⟩)
    (hx.snd.snd.fst.pair hz.snd.snd.snd.fst).ptree_ext
  exact draw.map (Y := fun i => Memory (q i) (w i)) (f := fun i => move (step i) (v i) (ct i) (x i))
    (move_time (step := fun p : Σ i, Str (w i) => step p.1) hn.weaken hw.weaken hv.weaken hc.weaken hx.weaken hz.weaken PTime.var)

def output {u b : ℕ} (x : Memory u b) : F2 := if x.1 = some true then 1 else 0
def experiment {u m b : ℕ} (step : Step m b) (v : Pair m) (ct : Str b)
    (R : RepliesAt u b) (fuel : ℕ) (x : Memory u b) :=
  (ticks (transition step v ct R) fuel x).map output

theorem experiment_time (hq : PTime e q) (hn : PTime e n) (hw : PTime e w)
    (hv : PTime e v) (hc : PTime e ct) (hx : PTime e x) (ht : StepTime e step) (hr : ReplyTime e R)
    {fuel : α → ℕ} (hf : PTime e fuel) :
    Sample e (fun i => experiment (step i) (v i) (ct i) (R i) (fuel i) (x i)) := by
  let Z := fun i => Memory (q i) (w i)
  have a : StepTime (ext e Z) (fun p => step p.1) :=
    ht.pull (fun p : Σ z : Σ i, Z i, Str (w z.1) × Str (w z.1) => ⟨p.1.1,p.2⟩) (PTree.self.fst.fst.node PTree.self.snd)
  have b : ReplyTime (ext e Z) (fun p => R p.1) :=
    hr.pull (fun p : Σ z : Σ i, Z i, Fin (q z.1+1) × Str (w z.1) => ⟨p.1.1,p.2⟩) (PTree.self.fst.fst.node PTree.self.snd)
  have sim := sample_ticks (memory_bound hq hw) hf hx
    (step := fun i => transition (step i) (v i) (ct i) (R i))
    (tick_time (x := fun p => p.2) hn.weaken hw.weaken hv.weaken hc.weaken PTime.var a b)
  refine sim.map (Y := fun _ => F2) (f := fun _ => output) ?_
  unfold output
  ptime

end CompactFE.PairMachine
