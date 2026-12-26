module
public import FE.Indexed
public import FE.Seed
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Section 3.5 on an encoded public circuit, with one N18 invocation
per garbling item. The local generator uses the same Gaussian experiment.
The tape and item sizes are parameters of the particular public topology. -/
noncomputable section
namespace CompactFE.Dynamic
open Topology Complexity Cryptography AnyInput ThreeXors.Paper
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3700000
variable {κ c₀ a₀ z p d S : ℕ} {I Y : Type} {run : I → Str p → Y}

structure Extension (κ c₀ : ℕ) {p : ℕ} {I Y : Type} (run : I → Str p → Y) where
  n : ℕ
  d : ℕ
  pos : 0 < d
  draw : Draw d
  order : Str p ≃ Fin (2^p)
  j : Fin (longSeed d)
  f : Query n
  input : I → Str p → Str n
  read : Str f.1 → Y
  correct : ∀ i x, read (f.2.run (input i x)) = run i x
  same : ∀ i i', run i = run i' → ∀ x, f.2.run (input i x) = f.2.run (input i' x)
  jobs : ∀ a, Job κ c₀
    ((circuit (draw.produce _) order j f (draw.indexed _ j) input).item a)
  m : ℕ
  β : ℕ
  L : ℕ
  widths : ∀ a, m ≤ (jobs a).p.m ∧ (jobs a).p.l ≤ L

namespace Extension
variable (E : Extension κ c₀ run) (O : Obf κ c₀ a₀)
def layout := circuit (E.draw.produce _) E.order E.j E.f (E.draw.indexed _ E.j) E.input
def items (a) : Printed (E.layout.item a) := (E.jobs a).print O
def count := Fintype.card (Idx (Message E.f (longSeed E.d)))
def wires := Fintype.card (Idx (TapeFor E.f (longSeed E.d)))
def print : Printed run where
  width := (E.layout.print (E.items O)).width
  issue := (E.layout.print (E.items O)).issue
  eval s x := E.read ((E.layout.print (E.items O)).eval s x)

def fail := (E.count:ℝ)*Job.error E.m
def loss (ζ : ℝ) :=
  let δ := Concrete.tableLoss (E.n+2) E.f.1 E.f.2.1 ζ
  Layout.loss p E.wires E.count (Job.loss E.L E.m E.β) (Concrete.missingLoss p ζ) (δ+δ)

structure Conditions (z S : ℕ) (ε : ℝ) (ρ : ℝ) (cutoff : ℕ) : Prop where
  large : ∃ t ≥ cutoff, E.d = 4^t
  accurate : Close (samplingLoss E.d) (law E.draw.sampler)
    ((errors E.d E.pos).iid (Fin (samples E.d)))
  inner : ∀ a, (E.jobs a).p.HypothesisFor z (E.jobs a).p.m E.β
  testSize : S ≤ 2^E.β
  work : ∃ H B r c : ℕ,
    E.layout.Costs (E.items O) S H ∧
    HasCirc (fun w : Stretch.State E.d => raw E.draw.sampler w.1 w.2) c ∧
    len (Str (longSeed E.d) × Str (longSeed E.d)) ≤ r ∧
    Draw.indexWork (Pke.Garble.Pads (longSeed E.d) (GC.Nodes (E.n+2) E.f.1 E.f.2.1)) E.d ≤ r ∧
    H + (2*H+1)*2 + r*c ≤ B ∧ H + 1*(r*c) + (1*p + 1)*(p*(r*c)) ≤ B ∧
    B+r*c ≤ Concrete.hardness ρ E.d ∧
    E.loss (r*(samplingLoss E.d + Concrete.error ρ E.d)) ≤ ε

variable {O : Obf κ c₀ a₀}
theorem correct_print (hO : ObfuscationWorks κ c₀ a₀ z O) :
    (E.print O).Correct E.fail := by
  intro i
  have h := E.layout.correct_print (E.items O)
    (fun a => (E.jobs a).correct_le hO (E.widths a).1) i
  apply le_trans _ h
  apply Law.pr_mono
  intro s bad good
  apply bad
  intro x
  exact (congrArg E.read (good x)).trans (E.correct i x)

theorem private_print {ε ρ : ℝ} {cutoff : ℕ}
    (hO : ObfuscationWorks κ c₀ a₀ z O) (cost : E.Conditions O z S ε ρ cutoff)
    (lwe : ∀ t ≥ cutoff, ∀ h, (experiment (4^t) h).DecisionHard
        (Concrete.hardness ρ (4^t)) (Concrete.error ρ (4^t))) :
    (E.print O).Private S ε := by
  have hard : (experiment E.d E.pos).DecisionHard
      (Concrete.hardness ρ E.d) (Concrete.error ρ E.d) := by
    obtain ⟨t,ht,eq⟩ := cost.large
    exact (show ∀ d : ℕ, d = 4^t → ∀ hd, (experiment d hd).DecisionHard
      (Concrete.hardness ρ d) (Concrete.error ρ d) from by rintro _ rfl; exact lwe t ht) _ eq _
  obtain ⟨H,B,r,c,tests,rawSize,treeLen,padLen,tableRoom,treeRoom,genRoom,le⟩ := cost.work
  obtain ⟨hg,hc⟩ := E.draw.block E.pos hard cost.accurate rawSize
  obtain ⟨tree,treeCost⟩ := E.draw.produce_secure _ hg hc genRoom treeLen
  have pad := E.draw.indexed_secure _ E.j hg hc genRoom treeLen padLen tableRoom
  have small (a) : ((E.items O) a).Private S (Job.loss E.L E.m E.β) :=
    fun i j eq => Indist.mono ((E.jobs a).private_le hO (cost.inner a) (E.widths a).1
      (E.widths a).2 i j eq) cost.testSize le_rfl
  let δ := Concrete.tableLoss (E.n+2) E.f.1 E.f.2.1 (r*(samplingLoss E.d + Concrete.error ρ E.d))
  have lit (i i' : I) (t : Str p) (e : E.layout.run i t = E.layout.run i' t) :
      Indist H (δ+δ) (E.layout.literalLaw i t) (E.layout.literalLaw i' t) := by
    have sim := literal_privacy (E.draw.produce _) E.order E.j E.f (E.draw.indexed _ E.j)
      E.input pad le_rfl
    have hl := sim i t
    change E.f.2.run (E.input i t) = E.f.2.run (E.input i' t) at e
    rw [e] at hl
    exact hl.trans (sim i' t).symm
  have good := E.layout.private_print (E.items O) tests small
    (Topology.hidden _ tree treeCost treeRoom) lit
  intro i i' eq
  exact Indist.mono (good i i' (funext (E.same i i' eq))) le_rfl le
end Extension
end CompactFE.Dynamic
