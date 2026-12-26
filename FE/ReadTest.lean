module
public import FE.ReaderWidthTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Continuation after an arbitrary issued key. Only the printed string
of this one key is a circuit input. All earlier information can be advice. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs PairMachine MonitorMachine
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
variable {κ c₀ a₀ u : ℕ} {sel : Bool}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)

def readScore (i : Index) (Q W : ℕ) (step : Step i.2 W) (bit : Bool)
    (r : Str (k u sel i)) (t : Str (b u i)) (J : IDs Q i.1) (fuel : ℕ)
    (st : Str W) (old : Option (Pair i.2)) (log : History Q W) (a : Fin (Q+1))
    (j : Str i.1) (f : Query i.2) (y : Str (D.keyJob O i f).width) :=
  probability step (fun v => buffer W (t,chooseRows
    (outer (leaf (D.core i).G (D.core i).R r t)) (side bit v)))
    (D.ordinaryReply O i W r J) fuel
    (MonitorMachine.start old log a st (buffer W (f,j,string y)))

variable {α : Type} {e : α → Complexity.Tree} {p : α → Index} {q w fuel : α → ℕ}
    {r : ∀ i, Str (k u sel (p i))} {J : ∀ i, IDs (q i) (p i).1}
    {t : ∀ i, Str (b u (p i))} {step : ∀ i, Step (p i).2 (w i)} {bit : α → Bool}
    {st : ∀ i, Str (w i)} {old : ∀ i, Option (Pair (p i).2)}
    {log : ∀ i, History (q i) (w i)} {a : ∀ i, Fin (q i+1)} {j : ∀ i, Str (p i).1}
    {f : ∀ i, Query (p i).2}

theorem read_test (h : D.Samplers) (printer : PPT (D.printReader O))
    (hp : PTime e p) (hq : PTime e q) (hw : PTime e w) (hb : PTime e bit)
    (hr : PTime e r) (ht : PTime e t) (hJ : PTime e J) (hl : PTime e fuel)
    (hs : PTime e st) (ho : PTime e old) (hg : PTime e log) (ha : PTime e a)
    (hj : PTime e j) (hf : PTime e f) (hstep : ∀ i, HasCirc (step i) (q i)) :
    ∃ B, PBound e B ∧ ∀ i, Testable (B i) (D.readScore O (p i) (q i) (w i) (step i)
      (bit i) (r i) (t i) (J i) (fuel i) (st i) (old i) (log i) (a i) (j i) (f i)) := by
  let X := fun i => Str (D.keyJob O (p i) (f i)).width
  have width := D.reader_width_time O printer hp hf
  let E := ext e X
  have var : PTime E (fun z => z.2) := PTime.var
  have bits : PTime E (fun z => string z.2) := PTime.ofFn width.weaken var.unlam
  have msg := Parser.buffer_time hw.weaken (hf.weaken.pair (hj.weaken.pair bits))
  let x := fun i (y : X i) => MonitorMachine.start (old i) (log i) (a i) (st i)
    (buffer (w i) (f i,j i,string y))
  have init : PTime E (fun z => x z.1 z.2) :=
    PTime.none.pair (ho.weaken.pair (hg.weaken.pair (ha.weaken.pair (hs.weaken.pair msg))))
  let reply := fun i (_ : X i) v => buffer (w i) (t i,chooseRows
    (outer (leaf (D.core (p i)).G (D.core (p i)).R (r i) (t i))) (side (bit i) v))
  let replies := fun i (_ : X i) => D.ordinaryReply O (p i) (w i) (r i) (J i)
  have hc : ChallengeTime E (fun z => reply z.1 z.2) :=
    D.challenge_time h hp.weaken hw.weaken hr.weaken ht.weaken hb.weaken
  have H : ReplyTime E (fun z => replies z.1 z.2) :=
    D.ordinary_reply_time O printer hp.weaken hq.weaken hw.weaken hr.weaken hJ.weaken
  exact MonitorMachine.transition_tests (step := step) (reply := reply) (R := replies) (x := x)
    (PSpace.cube width) hp.snd hw hq hl hq.pbound hstep hc init H

end CompactFE.Dynamic.Construction
