module
public import FE.PuncturedReply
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

def cutLaw (i : Index) (Q : ℕ) {W : ℕ} (st : Step i.2 W) (sideBit : Bool)
    (M : PublicMatrix (shortDim u i)) (g : Branches u sel i) (V : Bundle i.2 (k u sel i))
    (tag : Str (b u i)) (ids : IDs Q i.1) (z : Str ((D.family O).width i)) :=
  MonitorMachine.simulate st (fun v => buffer W (tag,chooseRows
    (outer V) (side sideBit v)))
    (D.newReply O i W g V tag ids) Q (MonitorMachine.start none 0 (Fin.last Q) 0 (buffer W (M,z)))

theorem cutLaw_eq (i : Index) (Q : ℕ) {W : ℕ} (st : Step i.2 W) (sideBit : Bool)
    (M : PublicMatrix (shortDim u i)) (g : Branches u sel i) (V : Bundle i.2 (k u sel i))
    (tag : Str (b u i)) (ids : IDs Q i.1) (z : Str ((D.family O).width i)) :
    (D.cutLaw O i Q st sideBit M g V tag ids z).pr (· = 1) =
      (((D.family O).code i).watch (D.controller O i Q st) sideBit Q M z tag V).score (fun a f =>
        (((D.family O).code i).replaced g V tag (ids a) f).bind (emit (ids a) f)) := by
  let cp := fun x => (tag,chooseRows (outer V) x)
  have eq := monitor_eq st (D.newReply O i W g V tag ids) cp sideBit Q 0 (buffer W (M,z)) none
    (Fin.last Q) _ le_rfl rfl 0 (D.newMatches O i W g V tag ids)
  have ok : valid (n := i.2) (w := W) 0 (Fin.last Q) = fun _ => True := by
    funext v
    exact propext (iff_true_intro (fun j hj => False.elim (not_lt_of_ge (Fin.le_last j) hj)))
  rw [ok] at eq
  refine Eq.trans ?_ eq
  unfold cutLaw MonitorMachine.simulate probability
  rw [Law.pr_map]
  congr 1
  funext y
  simp [MonitorMachine.output]

theorem cutLaw_time (h : D.Samplers) (printer : PPT (D.puncturedKey O))
    (hp : PTime e p) (hq : PTime e q) (hw : PTime e w)
    (hm : PTime e m) (hx : PTime e x) (hv : PTime e v) (ht : PTime e t) (hj : PTime e J) (hb : PTime e bit)
    (hs : StepTime e step) {z : ∀ i, Str ((D.family O).width (p i))} (hz : PTime e z) :
    Sample e (fun i => D.cutLaw O (p i) (q i) (step i) (bit i) (m i) (x i) (v i) (t i) (J i) (z i)) := by
  have H := newChallenge_time hp hw hv ht hb
  have key := D.new_reply_time O h printer hp hq hw hx hv ht hj
  have msg := Parser.buffer_time hw (hm.pair hz)
  let x := fun i => MonitorMachine.start (n := (p i).2) none 0 (Fin.last (q i)) 0
    (buffer (w i) (m i,z i))
  have init : PTime e x := by unfold x MonitorMachine.start; ptime
  exact simulate_time hp.snd hw hq H init hs key hq


def sharedLaw (i : Index) (Q : ℕ) {W : ℕ} (st : Step i.2 W) (sideBit : Bool)
    (M : PublicMatrix (shortDim u i)) (tag : Str (b u i)) (ids : IDs Q i.1)
    (y : Branches u sel i × Bundle i.2 (k u sel i)) :=
  (D.puncturedPublic O i (M,y.1)).bind fun z => D.cutLaw O i Q st sideBit M y.1 y.2 tag ids z

theorem sharedLaw_eq (i : Index) (Q : ℕ) {W : ℕ} (st : Step i.2 W) (sideBit : Bool)
    (M : PublicMatrix (shortDim u i)) (tag : Str (b u i)) (ids : IDs Q i.1)
    (y : Branches u sel i × Bundle i.2 (k u sel i)) :
    (D.sharedLaw O i Q st sideBit M tag ids y).pr (· = 1) =
      ((D.family O).code i).rootTest (D.controller O i Q st) sideBit M tag ids y := by
  simp only [sharedLaw, Law.pr_bind, cutLaw_eq]
  rfl

theorem sharedLaw_time (h : D.Samplers) (printer : PPT (D.puncturedKey O))
    (pub : PPT (D.puncturedPublic O)) (hp : PTime e p) (hq : PTime e q) (hw : PTime e w)
    (hm : PTime e m) (ht : PTime e t) (hj : PTime e J) (hb : PTime e bit)
    (hs : StepTime e step) (hx : PTime e x) (hv : PTime e v) :
    Sample e (fun i => D.sharedLaw O (p i) (q i) (step i) (bit i) (m i) (t i) (J i) (x i,v i)) := by
  have draw := (sample_iff.2 pub).pull (fun i => ⟨p i,m i,x i⟩) (PTree.node hp (hm.pair hx))
  exact draw.bind (Y := fun _ => F2)
    (ν := fun i z => D.cutLaw O (p i) (q i) (step i) (bit i) (m i) (x i) (v i) (t i) (J i) z)
    (D.cutLaw_time O h printer hp.weaken hq.weaken hw.weaken hm.weaken hx.weaken hv.weaken
      ht.weaken hj.weaken hb.weaken (extend_step hs) PTime.var)

end CompactFE.Dynamic.Construction
