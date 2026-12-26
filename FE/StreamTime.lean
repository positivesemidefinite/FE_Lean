module
public import FE.WireTime
public import FE.UniversalGenerator
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A machine computes each output bit by iterating the state transition
up to its block index. Intermediate states have fixed polynomial size. -/
noncomputable section
namespace CompactFE.Machine
open Complexity Cryptography Stretch Dynamic
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2100000

theorem at_block {K X : Type} (g : K → X × K) (m : ℕ) (s : K) (j : Fin m) :
    stream g m s j = (g ((fun x => (g x).2)^[j.val] s)).1 := by
  induction m generalizing s with
  | zero => exact j.elim0
  | succ m ih =>
    cases j using Fin.cases with
    | zero => simp [stream,link]
    | succ j =>
      rw [stream,link,Fin.cons_succ,Fin.val_succ,Function.iterate_succ_apply]
      exact ih _ j

variable {α : Type} {e : α → Complexity.Tree} {d m : α → ℕ}
    {D : ∀ i, Draw (d i)}
    {Y : α → Type} [∀ i, Bits (Y i)] [∀ i, AddCommGroup (Y i)] [∀ i, LinearBits (Y i)]
    [∀ i, Coded (Y i)] [∀ i, Coded (Idx (Y i))]

theorem draw_tag (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i))
    {z : ∀ i, State (d i)} (hz : PTime e z) :
    PTime e fun i => (D i).tag (z i).1 (z i).2 := by
  simp only [Draw.tag,hs]
  exact tag_time h hd ((PTime.const 2).mulNat (short h)) (fun i => (D i).fits) hz.fst hz.snd

theorem step_time (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i))
    {z : ∀ i, State (d i)} (hz : PTime e z) :
    PTime e fun i => (D i).step (z i) := by
  have side := halves_time (short h) (draw_tag h hd hs hz)
  exact side.fst.pair (hz.fst.pair side.snd)

theorem stream_time (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i))
    {z : ∀ i, State (d i)} (hz : PTime e z) (hm : PTime e m) :
    PTime e fun i => stream (D i).step (m i) (z i) := by
  let E := ext e fun i => Fin (m i)
  have st : PTime E (fun p => (fun x => ((D p.1).step x).2)^[p.2.val] (z p.1)) := by
    refine PTime.iterate (f := fun p x => ((D p.1).step x).2)
      (n := fun p => p.2.val) (x := fun p => z p.1) (state_bound (e := E) h.weaken) ?_
      (show PTime E (fun p => p.2.val) from PTree.self.snd) hz.weaken
    exact (step_time (e := ext E fun p => State (d p.1)) (D := fun p => D p.1.1) h.weaken.weaken (fun p => hd p.1.1)
      (fun p => hs p.1.1) PTime.var).snd
  have a := step_time (D := fun p => D p.1) (e := E) h.weaken
    (fun p => hd p.1) (fun p => hs p.1) st
  exact PTime.lam (.fin hm) (a.fst.congr (fun _ => at_block ..))

theorem produce_time (h : PTime e d) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, (D i).sampler = Interval.sampler (hd i))
    (hy : PSpace e Y) {x : ∀ i, Str (longSeed (d i))} (hx : PTime e x) :
    PTime e fun i => (D i).produce (Y i) (x i) :=
  select_time hy (fun i => (D i).bits)
    (stream_time h hd hs (start_time h hx) (PTime.len hy.idx))

end CompactFE.Machine
