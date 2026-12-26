module
public import FE.Hard
public import FE.Clock
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Composition at the quantifiers of the adaptive and selective games.
The bounds on the tests are circuit bounds, with no advantage hypothesis
on any functional encryption observer. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Concrete Complexity Cryptography Filter ThreeXors.Paper
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 3200000
variable {κ c₀ a₀ z u : ℕ} {sel : Bool} {ρ : ℝ}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)

def controller (i : Index) (Q : ℕ) {w : ℕ} (step : Step i.2 w)
    (pk : Pub u (D.family O).width i) :=
  interact (K := Key i) (C := Cipher u sel i) step Q 0 (buffer w pk)

def Accurate {d : ℕ} (h : 0 < d) (T : Draw d) :=
  Close (samplingLoss d) (law T.sampler) ((errors d h).iid (Fin (samples d)))

structure TestsCost (ρ : ℝ) (i : Index) (Q : ℕ) : Prop where
  bound : ∀ w ≤ Q, ∀ step : Step i.2 w, HasCirc step Q →
    (D.core i).Cost (D.publicJob O i) (D.keyJob O i) (D.controller O i Q step)
      Q (hardness ρ (shortDim u i)) Q

structure Resources (ρ : ℝ) (z : ℕ) (i : Index) (Q r : ℕ) : Prop where
  short : Accurate (sp _ _) (D.short i)
  long : Accurate (lp _ _ _) (D.long i)
  rawSize : HasCirc (fun w : Stretch.State (longDim u sel i) =>
    raw (D.long i).sampler w.1 w.2) r
  space : ∃ B, Budget i.2 i.1 (shortDim u i) (longDim u sel i) Q
    (hardness ρ (shortDim u i)) Q B r r (hardness ρ (longDim u sel i))
  inner : ∃ t, D.Inner O z ρ t i Q ∧ Method.From ρ t
  tests : D.TestsCost O ρ i Q

variable {O : Obf κ c₀ a₀}
theorem concrete (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ)
    (obf : ObfuscationWorks κ c₀ a₀ z O) (hs : D.Scales)
    (i : Index) {Q r : ℕ} (res : D.Resources O ρ z i Q r)
    (ht : Hard ρ (shortDim u i) (sp _ _)) (hd : Hard ρ (longDim u sel i) (lp _ _ _))
    (w : ℕ) (hw : w ≤ Q) (step : Step i.2 w) (cost : HasCirc step Q)
    (ann : sel = true → ∃ v, ∀ pk, Announces v (D.controller O i Q step pk)) :
    let E := ((D.family O).code i).scheme.real
    let A := D.controller O i Q step
    |accept queryEval A false E - accept queryEval A true E| ≤ upper u ρ sel i Q r := by
  obtain ⟨B,hB⟩ := res.space
  have sup := supply (D.short i) (D.long i) (sp _ _) (lp _ _ _) ht hd
    res.short res.long res.rawSize hB
  obtain ⟨t,hinner,localLWE⟩ := res.inner
  have h := D.finite obf hs i (fits_power hr hr' hu i) hinner localLWE sup
    (D.controller O i Q step) (res.tests.bound w hw step cost)
  by_cases e : sel = true
  · obtain ⟨v,hv⟩ := ann e
    unfold upper count
    rw [if_pos e, Nat.mul_zero, Nat.zero_add, pow_one]
    exact h.2 v hv
  · unfold upper count
    rw [if_neg e]
    exact h.1

def Enough (O : Obf κ c₀ a₀) (ρ : ℝ) (z : ℕ) :=
  ∀ c : ℕ, ∃ d : ℕ, ∀ᶠ l : ℕ in atTop, ∀ n ≤ (l+2)^c,
    D.Resources O ρ z (l,n) ((l+2)^c) ((l+2)^d)

theorem secure (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) (lwe : Assumption21 ρ)
    (obf : ObfuscationWorks κ c₀ a₀ z O) (hs : D.Scales)
    (enough : D.Enough O ρ z) : Secure (D.family O) := by
  intro c e
  obtain ⟨d,h⟩ := enough c
  filter_upwards [h,both (sel := sel) hr hr' hu lwe,uniform_bound (sel := sel) hr hr' hu c d e]
    with l hl hard bound
  intro n hn w hw step cost _ ann
  exact (D.concrete hr hr' hu obf hs (l,n) (hl n hn) (hard n).1 (hard n).2 w hw step cost ann).trans
    (bound n hn)

theorem satisfies (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) (lwe : Assumption21 ρ)
    (obf : ObfuscationWorks κ c₀ a₀ z O) (hs : D.Scales)
    (enough : D.Enough O ρ z) (uniform : Uniform (D.family O)) : Satisfies (D.family O) :=
  ⟨uniform,D.correct obf hs (tag_large hr hr' hu),D.secure hr hr' hu lwe obf hs enough⟩

end CompactFE.Dynamic.Construction
