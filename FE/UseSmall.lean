module
public import FE.SmallPrograms
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The internal scale constraints follow from the explicit output
length schedule, for all sufficiently large jobs. -/
noncomputable section
namespace CompactFE.Dynamic
open ThreeXors.Paper Target Complexity Cryptography Filter
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 4200000
variable {κ c₀ a₀ z S p m L β cutoff u : ℕ} {sel : Bool} {ρ : ℝ}
variable {I Y : Type} {run : I → Str p → Y}

def Selected (P : ObfuscatorParameters κ c₀) (β : ℕ) :=
  P.W = Arrays.size β ∧ P.j = Arrays.index (Arrays.unit β) ∧ P.m = Arrays.size β

def GoodFor (κ c₀ a β : ℕ) := ∀ P : ObfuscatorParameters κ c₀, Selected P β →
    P.HypothesisFor a P.m β

theorem good_for (hk : 0 < κ) (hr : 0 < ρ) (hr' : ρ < 1) (lwe : Assumption21 ρ) (c₀ a : ℕ) :
    ∀ᶠ β in atTop, GoodFor κ c₀ a β := by
  filter_upwards [Arrays.calibrated (c₀ := c₀) hk hr hr' lwe a] with β hβ
  rintro P ⟨hw,hj,hm⟩
  rw [hm]
  intro y hy
  exact (hβ _ hw hj y hy).mono (by positivity)
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.add_le_add_right (by omega) _)))

namespace Extension
variable (E : Extension κ c₀ run) (O : Obf κ c₀ a₀)

structure Schedule (S : ℕ) (ε : ℝ) (ρ : ℝ) (cutoff : ℕ) : Prop where
  large : ∃ t ≥ cutoff, E.d = 4^t
  accurate : Close (samplingLoss E.d) (law E.draw.sampler)
    ((errors E.d E.pos).iid (Fin (samples E.d)))
  inner : ∀ a, Selected (E.jobs a).p E.β
  testSize : S ≤ 2^E.β
  work : ∃ H B r c : ℕ,
    E.layout.Costs (E.items O) S H ∧
    HasCirc (fun w : Stretch.State E.d => raw E.draw.sampler w.1 w.2) c ∧
    len (Str (longSeed E.d) × Str (longSeed E.d)) ≤ r ∧
    Draw.indexWork (Pke.Garble.Pads (longSeed E.d) (GC.Nodes (E.n+2) E.f.1 E.f.2.1)) E.d ≤ r ∧
    H + (2*H+1)*2 + r*c ≤ B ∧ H + 1*(r*c) + (1*p + 1)*(p*(r*c)) ≤ B ∧
    B+r*c ≤ Concrete.hardness ρ E.d ∧
    E.loss (r*(samplingLoss E.d + Concrete.error ρ E.d)) ≤ ε

end Extension

def Method.Schedule (M : Method κ c₀ run) (O : Obf κ c₀ a₀)
    (m L β : ℕ) (ρ : ℝ) (cutoff : ℕ) : Prop :=
  match M with
  | .direct J => Selected J.p β
  | .expanded E => E.Schedule O (2^β) (Job.loss L m β) ρ cutoff


theorem Method.applied (M : Method κ c₀ run) {O : Obf κ c₀ a₀}
    (good : ∀ t ≥ β, GoodFor κ c₀ z t) (ok : M.Schedule O m L β ρ cutoff) :
    M.conditions O z m L β ρ cutoff := by
  cases M with
  | direct J => exact good _ le_rfl _ ok
  | expanded E =>
    change E.Schedule O _ _ ρ cutoff at ok
    have le := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ok.testSize
    exact ⟨ok.large,ok.accurate,fun a => good _ le _ (ok.inner a),ok.testSize,ok.work⟩

namespace Construction
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)

def Schedule (ρ : ℝ) : Prop :=
  ∀ t g : ℕ, ∀ᶠ l : ℕ in atTop, ∀ n ≤ (l+2)^g,
    let i := (l,n)
    (D.sender i).Schedule O (scale u i) (b u i) (power u i) ρ t ∧
    ∀ f, querySize f ≤ (l+2)^g →
      (D.reader i f).Schedule O (scale u i) (b u i) (power u i) ρ t

theorem remove_scales {O : Obf κ c₀ a₀} (hk : 0 < κ) (hr : 0 < ρ) (hr' : ρ < 1)
    (hu : 2 < (u:ℝ)*ρ) (lwe : Assumption21 ρ) (ok : D.Schedule O ρ) : D.LocalSecurity O z ρ := by
  obtain ⟨t₀,good⟩ := eventually_atTop.1 (good_for hk hr hr' lwe c₀ z)
  intro t c
  filter_upwards [ok t c,tag_large hr hr' hu 1,eventually_ge_atTop (2^t₀)] with l hl htag hlarge
  intro n hn
  rw [pow_one] at htag
  have bnd := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hlarge.trans htag)
  have allow : ∀ β ≥ power u (l,n), GoodFor κ c₀ z β := by
    intro β hβ
    have e : a u (l,n) = a u (l,0) := rfl
    apply good
    unfold power b at hβ
    omega
  obtain ⟨pub,keys⟩ := hl n hn
  exact ⟨Method.applied _ allow pub,fun f hf => Method.applied _ allow (keys f hf)⟩

theorem scheduled (hr : 0 < ρ) (hr' : ρ < 1) (lwe : Assumption21 ρ) :
    ∃ u : ℕ, 1/ρ < ((u:ℚ):ℝ) ∧ ∃ κ > 0, ∃ c₀ a₀ z, ∃ O : Obf κ c₀ a₀,
      ObfuscationWorks κ c₀ a₀ z O ∧
      ∀ sel : Bool, ∀ D : Construction κ c₀ u sel,
        D.Implementation O ρ → D.Schedule O ρ → Satisfies (D.family O) := by
  obtain ⟨κ,hκ,c₀,a₀,z,O,hO⟩ := provider
  obtain ⟨u,h⟩ := exists_nat_gt (2/ρ)
  have hu := (div_lt_iff₀ hr).mp h
  refine ⟨u,?_,κ,hκ,c₀,a₀,z,O,hO,fun sel D impl ok =>
    D.assemble O hr hr' hu lwe hO impl (D.remove_scales hκ hr hr' hu lwe ok)⟩
  rw [Rat.cast_natCast,div_lt_iff₀ hr]
  linarith

end Construction
end CompactFE.Dynamic
