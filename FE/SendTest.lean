module
public import FE.OrdinaryTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The public-program test in Variable.Costs, with arbitrary identifiers,
public matrix, challenge tag and seed as advice. Only the reader printer
is needed for the real key replies. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs PairMachine MonitorMachine
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1500000
variable {κ c₀ a₀ u : ℕ} {sel : Bool}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)
variable {α : Type} {e : α → Complexity.Tree} {p : α → Index} {q w : α → ℕ}
    {r : ∀ i, Str (k u sel (p i))} {J : ∀ i, IDs (q i) (p i).1}
    {t : ∀ i, Str (b u (p i))} {m : ∀ i, PublicMatrix (shortDim u (p i))}
    {step : ∀ i, Step (p i).2 (w i)} {bit : α → Bool}

theorem bundle_time (h : D.Samplers) (hp : PTime e p)
    (hr : PTime e r) (ht : PTime e t) :
    PTime e fun i => leaf (D.core (p i)).G (D.core (p i)).R (r i) (t i) := by
  obtain ⟨S,L⟩ := dims hp u sel
  have K := Machine.long L
  have space : PSpace e fun i => Bundle (p i).2 (k u sel (p i)) :=
    .prod (.cube hp.snd) (.arrow (.fin hp.snd) (.arrow (.const F2) (.cube K)))
  have P := path_time (D := fun i => D.long (p i)) L (fun i => lp u sel (p i))
    (fun i => h.long (p i)) hr ((PTime.const 2).mulNat (Machine.short S)) ht
  exact produce_time (D := fun i => D.long (p i)) L (fun i => lp u sel (p i))
    (fun i => h.long (p i)) space P

theorem challenge_time (h : D.Samplers) (hp : PTime e p)
    (hw : PTime e w) (hr : PTime e r) (ht : PTime e t) (hb : PTime e bit) :
    ChallengeTime e fun i v => buffer (w i) (t i,chooseRows
      (outer (leaf (D.core (p i)).G (D.core (p i)).R (r i) (t i))) (side (bit i) v)) := by
  have k := Machine.long (dims hp u sel).2
  have n := hp.snd
  have H := D.bundle_time h hp hr ht
  apply Parser.buffer_time hw.weaken
  unfold chooseRows outer side
  ptime

theorem send_test (h : D.Samplers) (printer : PPT (D.printReader O))
    (hp : PTime e p) (hq : PTime e q) (hw : PTime e w)
    (width : PTime e fun i => (D.family O).width (p i))
    (hm : PTime e m) (hr : PTime e r) (ht : PTime e t) (hj : PTime e J) (hb : PTime e bit)
    (hstep : ∀ i, HasCirc (step i) (q i)) :
    ∃ B, PBound e B ∧ ∀ i, Testable (B i) (((D.family O).code (p i)).before
      (D.controller O (p i) (q i) (step i)) (bit i) (m i) (r i) (t i) (J i)) := by
  let X := fun i => Str ((D.family O).width (p i))
  let C := fun i => Cipher u sel (p i)
  let K := fun i => Key (p i)
  let enc := fun i (_ : X i) (x : Str (p i).2) => (t i,chooseRows
    (outer (leaf (D.core (p i)).G (D.core (p i)).R (r i) (t i))) x)
  let ans := fun i (_ : X i) (j : Fin (q i)) => ((D.family O).code (p i)).ordinary (r i) (J i j)
  let replies := fun i (_ : X i) => D.ordinaryReply O (p i) (w i) (r i) (J i)
  let msg := fun i (z : X i) => buffer (w i) (m i,z)
  have hc : ChallengeTime (ext e X) (fun p v => buffer (w p.1) (enc p.1 p.2 (side (bit p.1) v))) :=
    D.challenge_time h hp.weaken hw.weaken hr.weaken ht.weaken hb.weaken
  have init : PTime (ext e X) (fun z => msg z.1 z.2) :=
    Parser.buffer_time hw.weaken (hm.weaken.pair PTime.var)
  have H : ReplyTime (ext e X) (fun z => replies z.1 z.2) :=
    D.ordinary_reply_time O printer hp.weaken hq.weaken hw.weaken hr.weaken hj.weaken
  exact monitor_tests (C := C) (K := K) (cipher := enc) (keys := ans) (R := replies)
    (msg := msg) (step := step) (PSpace.cube width) hp.snd hw hq hq.pbound hstep bit hc
    init H (fun i _ => D.ordinary_matches O (p i) (w i) (r i) (J i))

end CompactFE.Dynamic.Construction
