module
public import FE.StepAdvice
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A circuit bound for the score in a fixed challenge fibre. The
polynomial depends on the reply and input algorithms, and is shared
by the entire indexed family of controller circuits. -/
noncomputable section
namespace CompactFE.PairMachine
open Target Complexity Cryptography Dialogue Machine
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000

variable {α : Type} {e : α → Complexity.Tree} {X : α → Type}
    [∀ i, Bits (X i)] [∀ i, Coded (X i)] [∀ i, Coded (Idx (X i))]
    [∀ i, AddCommGroup (X i)] [∀ i, LinearBits (X i)]
    {n w q fuel s : α → ℕ} {step : ∀ i, Step (n i) (w i)}
    {v : ∀ i, X i → Pair (n i)} {ct : ∀ i, X i → Str (w i)}
    {R : ∀ i, X i → RepliesAt (q i) (w i)}
    {x : ∀ i, X i → Memory (q i) (w i)}

theorem transition_tests (space : PSpace e X)
    (hn : PTime e n) (hw : PTime e w) (hq : PTime e q) (hf : PTime e fuel)
    (hs : PBound e s) (hstep : ∀ i, HasCirc (step i) (s i))
    (hv : PTime (ext e X) fun p => v p.1 p.2)
    (hc : PTime (ext e X) fun p => ct p.1 p.2)
    (hx : PTime (ext e X) fun p => x p.1 p.2)
    (hr : ReplyTime (ext e X) fun p => R p.1 p.2) :
    ∃ b, PBound e b ∧ ∀ i, Testable (b i) (fun u =>
      scoreAt (step i) (v i u) (ct i u) (R i u) (fuel i) (x i u)) := by
  obtain ⟨d,hd,he,H⟩ := step_advice hn hw hs hstep
  let A := Σ i, X i
  have E := he.ext_map X
  have T : StepTime (ext d X) (fun p => step p.1) :=
    H.pull (fun p : Σ a : A, Str (w a.1) × Str (w a.1) => ⟨p.1.1,p.2⟩)
      (PTree.self.fst.fst.node PTree.self.snd)
  have G : ReplyTime (ext d X) (fun p => R p.1 p.2) :=
    hr.pull id (E.ext_map (fun p : A => Fin (q p.1+1) × Str (w p.1)))
  let μ := fun i u => experiment (step i) (v i u) (ct i u) (R i u) (fuel i) (x i u)
  have gen : Sample (ext d X) (fun p => μ p.1 p.2) :=
    experiment_time (hq.pull id he).weaken (hn.pull id he).weaken (hw.pull id he).weaken
      (hv.pull id E) (hc.pull id E) (hx.pull id E) T G (hf.pull id he).weaken
  obtain ⟨c,C⟩ := samplable_tests (μ := μ) (space.pull id he) gen
  refine ⟨_,(hd.add (.const 1)).pow c,fun i => ?_⟩
  have eq (u : X i) : (μ i u).pr (· = 1) =
      scoreAt (step i) (v i u) (ct i u) (R i u) (fuel i) (x i u) := by
    unfold μ experiment scoreAt
    rw [Law.pr_map]
    congr 1
    funext y
    simp [output]
  exact (funext eq) ▸ C i

variable {K C : α → Type} [∀ i, Coded (K i)] [∀ i, Coded (C i)]
    {cipher : ∀ i, X i → C i} {msg : ∀ i, X i → Str (w i)}
    {keys : ∀ i, X i → Replies (q i) (Query (n i)) (K i)}

theorem fibre_tests (space : PSpace e X)
    (hn : PTime e n) (hw : PTime e w) (hq : PTime e q)
    (hs : PBound e s) (hstep : ∀ i, HasCirc (step i) (s i))
    (hv : PTime (ext e X) fun p => v p.1 p.2)
    (hc : PTime (ext e X) fun p => cipher p.1 p.2)
    (hm : PTime (ext e X) fun p => msg p.1 p.2)
    (hr : ReplyTime (ext e X) fun p => R p.1 p.2)
    (matchR : ∀ i u, Matches (R i u) (Fin.last (q i)) (keys i u)) :
    ∃ b, PBound e b ∧ ∀ i, Testable (b i) (fun u =>
      (compile queryEval (v i u) (cipher i u)
        (interact (step i) (q i) 0 (msg i u)) false (q i)).score (keys i u)) := by
  let start := fun i u => live false (Fin.last (q i)) 0 (msg i u)
  have init : PTime (ext e X) (fun p => start p.1 p.2) := by
    unfold start live
    have a := hq.weaken (ι := X)
    have b := hw.weaken (ι := X)
    ptime
  obtain ⟨b,hb,h⟩ := transition_tests (step := step) (v := v) (R := R) (x := start)
    (ct := fun i u => buffer (w i) (cipher i u)) space hn hw hq hq hs hstep hv
    (Parser.buffer_time hw.weaken hc) init hr
  refine ⟨b,hb,fun i => ?_⟩
  have eq := fun u => score_eq (step i) (v i u) (R i u) (cipher i u) (q i) 0
    (msg i u) false (Fin.last (q i)) (keys i u) le_rfl (matchR i u)
  rw [← funext eq]
  exact h i

end CompactFE.PairMachine
