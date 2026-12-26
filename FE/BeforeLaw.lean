module
public import FE.SendBudget
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A bit-valued experiment for the ordinary controller. Its probability
is the exact real-valued score used in both the direct tag test and the
public-program test. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs PairMachine MonitorMachine
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1400000
variable {κ c₀ a₀ u : ℕ} {sel : Bool}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)
variable {α : Type} {e : α → Complexity.Tree} {p : α → Index} {q w : α → ℕ}
    {r : ∀ i, Str (k u sel (p i))} {J : ∀ i, IDs (q i) (p i).1}
    {t : ∀ i, Str (b u (p i))} {m : ∀ i, PublicMatrix (shortDim u (p i))}
    {step : ∀ i, Step (p i).2 (w i)} {bit : α → Bool}

def beforeLaw (i : Index) (Q : ℕ) {W : ℕ} (st : Step i.2 W) (sideBit : Bool)
    (M : PublicMatrix (shortDim u i)) (s : Str (k u sel i))
    (tag : Str (b u i)) (ids : IDs Q i.1) (z : Str ((D.family O).width i)) :=
  MonitorMachine.simulate st (fun v => buffer W (tag,chooseRows
    (outer (leaf (D.core i).G (D.core i).R s tag)) (side sideBit v)))
    (D.ordinaryReply O i W s ids) Q (MonitorMachine.start none 0 (Fin.last Q) 0 (buffer W (M,z)))

theorem beforeLaw_eq (i : Index) (Q : ℕ) {W : ℕ} (st : Step i.2 W) (sideBit : Bool)
    (M : PublicMatrix (shortDim u i)) (s : Str (k u sel i))
    (tag : Str (b u i)) (ids : IDs Q i.1) (z : Str ((D.family O).width i)) :
    (D.beforeLaw O i Q st sideBit M s tag ids z).pr (· = 1) =
      ((D.family O).code i).before (D.controller O i Q st) sideBit M s tag ids z := by
  let cp := fun x => (tag,chooseRows (outer (leaf (D.core i).G (D.core i).R s tag)) x)
  have eq := monitor_eq st (D.ordinaryReply O i W s ids) cp sideBit Q 0 (buffer W (M,z)) none
    (Fin.last Q) _ le_rfl rfl 0 (D.ordinary_matches O i W s ids)
  have ok : valid (n := i.2) (w := W) 0 (Fin.last Q) = fun _ => True := by
    funext v
    exact propext (iff_true_intro (fun j hj => False.elim (not_lt_of_ge (Fin.le_last j) hj)))
  rw [ok] at eq
  refine Eq.trans ?_ eq
  unfold beforeLaw MonitorMachine.simulate probability
  rw [Law.pr_map]
  congr 1
  funext y
  simp [MonitorMachine.output]

theorem beforeLaw_time (h : D.Samplers) (printer : PPT (D.printReader O))
    (hp : PTime e p) (hq : PTime e q) (hw : PTime e w)
    (hm : PTime e m) (hr : PTime e r) (ht : PTime e t) (hj : PTime e J) (hb : PTime e bit)
    (hs : StepTime e step) {z : ∀ i, Str ((D.family O).width (p i))} (hz : PTime e z) :
    Sample e (fun i => D.beforeLaw O (p i) (q i) (step i) (bit i) (m i) (r i) (t i) (J i) (z i)) := by
  have H := D.challenge_time h hp hw hr ht hb
  have key := D.ordinary_reply_time O printer hp hq hw hr hj
  have msg := Parser.buffer_time hw (hm.pair hz)
  let x := fun i => MonitorMachine.start (n := (p i).2) none 0 (Fin.last (q i)) 0
    (buffer (w i) (m i,z i))
  have init : PTime e x := by unfold x MonitorMachine.start; ptime
  exact simulate_time hp.snd hw hq H init hs key hq

end CompactFE.Dynamic.Construction
