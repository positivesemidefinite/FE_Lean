module
public import FE.Arithmetic
public import FE.General
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! All reductions applied to one construction. Prepared only asks for
resource bounds and sampler accuracy. The modular identity is proved.
No hint, weak function, pad or obfuscator security is included there. -/
noncomputable section
namespace CompactFE.Dynamic
open ThreeXors.Paper Target Complexity Cryptography Filter
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {κ c₀ a₀ z c h i₀ S p m L β cutoff u : ℕ} {sel : Bool} {ρ : ℝ}
variable {I Y : Type} {run : I → Str p → Y}

namespace Extension
variable (E : Extension κ c₀ run) (O : Obf κ c₀ a₀)

structure Prepared (z c h i₀ S : ℕ) (ε : ℝ) (ρ : ℝ) (cutoff : ℕ) : Prop where
  large : ∃ t ≥ cutoff, E.d = 4^t
  accurate : Close (samplingLoss E.d) (law E.draw.sampler)
    ((errors E.d E.pos).iid (Fin (samples E.d)))
  inner : ∀ a, Arrays.Sizes ρ c h i₀ (E.jobs a).p.toSetting z (E.jobs a).p.m E.β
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

def Method.Prepared (M : Method κ c₀ run) (O : Obf κ c₀ a₀)
    (z c h i₀ m L β : ℕ) (ρ : ℝ) (cutoff : ℕ) : Prop :=
  match M with
  | .direct J => Arrays.Sizes ρ c h i₀ J.p.toSetting z J.p.m β
  | .expanded E => E.Prepared O z c h i₀ (2^β) (Job.loss L m β) ρ cutoff

def Transfer (ρ : ℝ) (c h i₀ : ℕ) :=
  ∀ {κ c₀ : ℕ} (s : Setting κ c₀) (a m β : ℕ),
      Arrays.Sizes ρ c h i₀ s a m β → s.HypothesisFor a m β

theorem Method.ready (M : Method κ c₀ run) {O : Obf κ c₀ a₀}
    (transfer : Transfer ρ c h i₀) (ok : M.Prepared O z c h i₀ m L β ρ cutoff) :
    M.conditions O z m L β ρ cutoff := by
  cases M with
  | direct J => exact transfer J.p.toSetting _ _ _ ok
  | expanded E =>
    change E.Prepared O z c h i₀ _ _ ρ cutoff at ok
    exact ⟨ok.large,ok.accurate,fun a => transfer _ _ _ _ (ok.inner a),ok.testSize,ok.work⟩

namespace Construction
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)

def Prepared (z c h i₀ : ℕ) (ρ : ℝ) : Prop :=
  ∀ t g : ℕ, ∀ᶠ l : ℕ in atTop, ∀ n ≤ (l+2)^g,
    let i := (l,n)
    (D.sender i).Prepared O z c h i₀ (scale u i) (b u i) (power u i) ρ t ∧
    ∀ f, querySize f ≤ (l+2)^g →
      (D.reader i f).Prepared O z c h i₀ (scale u i) (b u i) (power u i) ρ t

theorem local_security (transfer : Transfer ρ c h i₀)
    (ok : D.Prepared O z c h i₀ ρ) : D.LocalSecurity O z ρ := by
  intro t g
  filter_upwards [ok t g] with l hl
  intro n hn
  obtain ⟨pub,keys⟩ := hl n hn
  exact ⟨Method.ready _ transfer pub,fun f hf => Method.ready _ transfer (keys f hf)⟩

/-- The strongest composition theorem. The existential construction
satisfying both remaining premises is still required for the compact functional encryption theorem. -/
theorem linked (hr : 0 < ρ) (hr' : ρ < 1) (lwe : Assumption21 ρ) :
    ∃ u : ℕ, 1/ρ < ((u:ℚ):ℝ) ∧ ∃ κ > 0, ∃ c₀ a₀ z c h i₀, ∃ O : Obf κ c₀ a₀,
      ObfuscationWorks κ c₀ a₀ z O ∧
      ∀ sel : Bool, ∀ D : Construction κ c₀ u sel,
        D.Implementation O ρ → D.Prepared O z c h i₀ ρ → Satisfies (D.family O) := by
  obtain ⟨u,hu,κ,hκ,c₀,a₀,z,O,hO,reduce⟩ := reduction hr hr' lwe
  obtain ⟨c,h,i₀,transfer⟩ := Arrays.from_arithmetic hr hr' lwe
  exact ⟨u,hu,κ,hκ,c₀,a₀,z,c,h,i₀,O,hO,fun sel D impl ok =>
    reduce sel D impl (D.local_security O transfer ok)⟩

end Construction
end CompactFE.Dynamic
