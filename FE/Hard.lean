module
public import FE.Limit
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! No independently assumed hardness for either generator. The same
eventual hypothesis applies at both powers of four, uniformly in n. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Concrete Complexity Cryptography Filter
variable {u : ℕ} {sel : Bool} {ρ : ℝ}

theorem sp (u : ℚ) (i : Index) : 0 < shortDim u i := by
  unfold shortDim dim
  positivity
theorem lp (u : ℚ) (sel : Bool) (i : Index) : 0 < longDim u sel i := by
  unfold longDim dim
  positivity

theorem fits_power (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) (i : Index) :
    hardness ρ (shortDim u i) ≤ 2^power u i := by
  have high : level ρ (shortDim u i) ≤ shortDim u i :=
    (Target.scale hr hr' hu (Nat.clog 2 (i.1+2)) (Nat.clog_pos (by decide) (by omega))).2
  exact Nat.pow_le_pow_right (by decide) (high.trans (by unfold power b a shortSeed coins; omega))

def Hard (ρ : ℝ) (d : ℕ) (h : 0 < d) :=
  (experiment d h).DecisionHard (hardness ρ d) (error ρ d)

theorem powers (lwe : Assumption21 ρ) :
    ∃ M : ℕ, ∀ d ≥ M, (∃ i : ℕ, d = 4^i) → ∀ hd, Hard ρ d hd := by
  obtain ⟨i₀,h⟩ := eventually_atTop.1 lwe
  refine ⟨4^i₀,?_⟩
  rintro _ hd ⟨j,rfl⟩ _
  exact h j ((Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp hd)

theorem both (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) (lwe : Assumption21 ρ) :
    ∀ᶠ l : ℕ in atTop, ∀ n : ℕ,
      Hard ρ (shortDim u (l,n)) (sp _ _) ∧ Hard ρ (longDim u sel (l,n)) (lp _ _ _) := by
  obtain ⟨M,h⟩ := powers lwe
  filter_upwards [eventually_ge_atTop (2^M),eventually_ge_atTop M] with l hl hl'
  intro n
  have dim_ge (s : ℕ) (pos : 1 ≤ s) (low : M ≤ s) : M ≤ dim u s := by
    have e := Target.scale hr hr' hu s pos
    exact low.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (e.1.trans e.2))
  refine ⟨h _ (dim_ge _ (Nat.clog_pos (by decide) (by omega)) ?_) ⟨_,rfl⟩ _,
    h _ (dim_ge _ ?_ ?_) ⟨_,rfl⟩ _⟩
  · exact ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)).le
  all_goals split <;> omega
end CompactFE.Dynamic.Construction
