module
public import FE.MonitorTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Polynomial circuits for an adaptive observer, uniformly over starting
configurations. These include continuations with a fixed past and a fresh
answer to the current request. The secret-key laws enter only through
a sampler for their padded replies. -/
noncomputable section
namespace CompactFE.MonitorMachine
open Target Complexity Cryptography Dialogue Machine PairMachine
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1400000
variable {α : Type} {e : α → Complexity.Tree} {X : α → Type}
    [∀ i, Bits (X i)] [∀ i, Coded (X i)] [∀ i, Coded (Idx (X i))]
    [∀ i, AddCommGroup (X i)] [∀ i, LinearBits (X i)]
    {n w q fuel s : α → ℕ} {step : ∀ i, Step (n i) (w i)}
    {reply : ∀ i, X i → Pair (n i) → Str (w i)}
    {R : ∀ i, X i → RepliesAt (q i) (w i)}
    {x : ∀ i, X i → State (n i) (q i) (w i)}

theorem transition_tests (space : PSpace e X)
    (hn : PTime e n) (hw : PTime e w) (hq : PTime e q) (hf : PTime e fuel)
    (hs : PBound e s) (hstep : ∀ i, HasCirc (step i) (s i))
    (hc : ChallengeTime (ext e X) fun p => reply p.1 p.2)
    (hx : PTime (ext e X) fun p => x p.1 p.2)
    (hr : ReplyTime (ext e X) fun p => R p.1 p.2) :
    ∃ b, PBound e b ∧ ∀ i, Testable (b i) (fun u =>
      probability (step i) (reply i u) (R i u) (fuel i) (x i u)) := by
  obtain ⟨d,hd,he,H⟩ := step_advice hn hw hs hstep
  let A := Σ i, X i
  have E := he.ext_map X
  have T : StepTime (ext d X) (fun p => step p.1) :=
    H.pull (fun p : Σ a : A, Str (w a.1) × Str (w a.1) => ⟨p.1.1,p.2⟩)
      (PTree.self.fst.fst.node PTree.self.snd)
  have G : ReplyTime (ext d X) (fun p => R p.1 p.2) :=
    hr.pull id (E.ext_map (fun p : A => Fin (q p.1+1) × Str (w p.1)))
  have F : ChallengeTime (ext d X) (fun p => reply p.1 p.2) :=
    hc.pull id (E.ext_map (fun p : A => Pair (n p.1)))
  let μ := fun i u => simulate (step i) (reply i u) (R i u) (fuel i) (x i u)
  have gen : Sample (ext d X) (fun p => μ p.1 p.2) :=
    simulate_time (hn.pull id he).weaken (hw.pull id he).weaken (hq.pull id he).weaken
      F (hx.pull id E) T G (hf.pull id he).weaken
  obtain ⟨c,C⟩ := samplable_tests (μ := μ) (space.pull id he) gen
  refine ⟨_,(hd.add (.const 1)).pow c,fun i => ?_⟩
  have eq (u : X i) : (μ i u).pr (· = 1) =
      probability (step i) (reply i u) (R i u) (fuel i) (x i u) := by
    unfold μ simulate probability
    rw [Law.pr_map]
    congr 1
    funext y
    simp [output]
  exact (funext eq) ▸ C i

variable {K C : α → Type} [∀ i, Coded (K i)] [∀ i, Coded (C i)]
    {cipher : ∀ i, X i → Str (n i) → C i} {msg : ∀ i, X i → Str (w i)}
    {keys : ∀ i, X i → Replies (q i) (Query (n i)) (K i)}

theorem monitor_tests (space : PSpace e X)
    (hn : PTime e n) (hw : PTime e w) (hq : PTime e q)
    (hs : PBound e s) (hstep : ∀ i, HasCirc (step i) (s i)) (bit : α → Bool)
    (hc : ChallengeTime (ext e X) fun p v => buffer (w p.1) (cipher p.1 p.2 (side (bit p.1) v)))
    (hm : PTime (ext e X) fun p => msg p.1 p.2)
    (hr : ReplyTime (ext e X) fun p => R p.1 p.2)
    (matchR : ∀ i u, Matches (R i u) (Fin.last (q i)) (keys i u)) :
    ∃ b, PBound e b ∧ ∀ i, Testable (b i) (fun u =>
      (monitor queryEval (cipher i u) (bit i) (interact (step i) (q i) 0 (msg i u))
        (fun _ => True) none (q i)).score (keys i u)) := by
  let init := fun i u => start (n := n i) none 0 (Fin.last (q i)) 0 (msg i u)
  have initTime : PTime (ext e X) (fun p => init p.1 p.2) := by
    unfold init start
    have a := hq.weaken (ι := X)
    have b := hw.weaken (ι := X)
    ptime
  obtain ⟨b,hb,h⟩ := MonitorMachine.transition_tests (step := step) (R := R) (x := init)
    (reply := fun i u v => buffer (w i) (cipher i u (side (bit i) v)))
    space hn hw hq hq hs hstep hc initTime hr
  refine ⟨b,hb,fun i => ?_⟩
  have eq := fun u => monitor_eq (step i) (R i u) (cipher i u) (bit i) (q i) 0
    (msg i u) none (Fin.last (q i)) (keys i u) le_rfl rfl 0 (matchR i u)
  have ok : valid (n := n i) (w := w i) 0 (Fin.last (q i)) = fun _ => True := by
    funext v
    apply propext
    exact iff_true_intro (fun j hj => False.elim (not_lt_of_ge (Fin.le_last j) hj))
  simp only [ok] at eq
  rw [← funext eq]
  exact h i

end CompactFE.MonitorMachine
