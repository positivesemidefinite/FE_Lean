module
public import FE.SharedLaw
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

theorem shared_test (h : D.Samplers) (printer : PPT (D.puncturedKey O)) (pub : PPT (D.puncturedPublic O))
    (hp : PTime e p) (hq : PTime e q) (hw : PTime e w) (hm : PTime e m)
    (ht : PTime e t) (hj : PTime e J) (hb : PTime e bit)
    (hstep : ∀ i, HasCirc (step i) (q i)) :
    ∃ B, PBound e B ∧ ∀ i, Testable (B i) (((D.family O).code (p i)).rootTest
      (D.controller O (p i) (q i) (step i)) (bit i) (m i) (t i) (J i)) := by
  obtain ⟨d,hd,he,H⟩ := step_advice hp.snd hw hq.pbound hstep
  have P := hp.pull id he
  let X := fun i => Branches u sel (p i) × Bundle (p i).2 (k u sel (p i))
  have spc : PSpace d X := .prod (branch_space P u sel) (bundle_space P u sel)
  have var : PTime (ext d X) (fun z => z.2) := PTime.var
  let μ := fun i => D.sharedLaw O (p i) (q i) (step i) (bit i) (m i) (t i) (J i)
  have draw : Sample (ext d X) (fun z => μ z.1 z.2) :=
    D.sharedLaw_time O h printer pub P.weaken (hq.pull id he).weaken (hw.pull id he).weaken
      (hm.pull id he).weaken (ht.pull id he).weaken (hj.pull id he).weaken
      (hb.pull id he).weaken (extend_step H) var.fst var.snd
  obtain ⟨c,C⟩ := samplable_tests (μ := μ) spc draw
  refine ⟨_,(hd.add (.const 1)).pow c,fun i => ?_⟩
  simpa only [μ,sharedLaw_eq] using C i

theorem shared_eventually (h : D.Narrow O) (printer : PPT (D.puncturedKey O)) (pub : PPT (D.puncturedPublic O))
    (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) (c : ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ n ≤ (l+2)^c, ∀ W ≤ (l+2)^c, ∀ step : Step n W,
    HasCirc step ((l+2)^c) → ∀ bit m t (J : IDs ((l+2)^c) l),
      Testable (hardness ρ (shortDim u (l,n)))
        (((D.family O).code (l,n)).rootTest (D.controller O (l,n) ((l+2)^c) step) bit m t J) := by
  let A := SendCase u sel c
  let Q := fun i : A => (i.p.1+2)^c
  let base := fun i : A => enc (i.p,Q i,i.w,(D.family O).width i.p,i.bit)
  let e := fun i : A => Complexity.Tree.node (base i) (enc (i.m,i.r,i.t,i.J))
  have p0 : PTime base (fun i => i.p) := PTree.self.fst
  have q0 : PTime base Q := PTree.self.snd.fst
  have S := advice_data (u := u) (sel := sel) p0 q0 SendCase.m SendCase.r SendCase.t SendCase.J
  have P : PBound base (fun i => (e i).size) := (PBound.size.add S).add (.const 1)
  have H := D.advice_base O (p := SendCase.p) (w := SendCase.w) (q := Q)
    h (c := c) (fun _ => rfl) SendCase.message SendCase.width SendCase.bit
  have hp : PTime e (fun i => i.p) := PTree.self.fst.fst
  have hq : PTime e Q := PTree.self.fst.snd.fst
  have hw : PTime e (fun i => i.w) := PTree.self.fst.snd.snd.fst
  have hb : PTime e (fun i => i.bit) := PTree.self.fst.snd.snd.snd.snd
  have hd : PTime e (fun i => (i.m,i.r,i.t,i.J)) := PTree.self.snd
  obtain ⟨B,hB,tests⟩ := D.shared_test O (step := SendCase.step) (m := SendCase.m)
    (t := SendCase.t) (J := SendCase.J) (bit := SendCase.bit) h.1.samplers printer pub hp hq hw
    hd.fst hd.snd.snd.fst hd.snd.snd.snd hb SendCase.gates
  have final : PBound (fun i : A => enc i.p.1) B := (hB.pull_of_size id P).pull_of_size id H
  filter_upwards [small_test (p := SendCase.p) final hr hr' hu] with l hl
  intro n hn w hw step hs bit m t J
  let i : A := ⟨(l,n),w,hn,hw,step,hs,bit,m,0,t,J⟩
  exact (tests i).mono (hl i rfl)


end CompactFE.Dynamic.Construction
