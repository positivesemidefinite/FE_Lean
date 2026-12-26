module
public import FE.Rates
public import FE.Target
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Section 4.5. An integer u with uρ > 2 suffices for both scales.
Rounding dimensions up to powers of four does not affect the bounds. -/
noncomputable section
namespace CompactFE.Target
open Filter Shared Concrete
variable {u : ℕ} {ρ : ℝ} {a n d : ℕ → ℕ}

theorem square_superlog (ha : ∀ i, (Nat.clog 2 (i+2))^2 ≤ a i) : Superlog a := by
  intro c
  filter_upwards [eventually_ge_atTop (2^c)] with i hi
  have hc : c < Nat.clog 2 (i+2) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)
  calc
    i^c ≤ (2^Nat.clog 2 (i+2))^c :=
      Nat.pow_le_pow_left (le_trans (by omega : i ≤ i+2) (Nat.le_pow_clog (by decide) _)) c
    _ ≤ 2^(a i) := by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide)
        (le_trans (Nat.mul_le_mul_left _ hc.le) (by simpa only [sq] using ha i))

theorem dim_bounds (s : ℕ) (hs : 1 ≤ s) : s^u ≤ dim u s ∧ dim u s ≤ 4*s^u := by
  simp only [dim,Rat.cast_natCast,Real.rpow_natCast,← Nat.cast_pow,Nat.ceil_natCast]
  constructor
  · exact (Nat.le_pow_clog (by decide : 1 < 4) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  · by_cases h : 1 < s^u
    · have hpos := Nat.clog_pos (by decide : 1 < 4) h
      rw [max_eq_right hpos,← Nat.succ_pred_eq_of_pos hpos,pow_succ,mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self (by decide) h).le
    · have eq : s^u = 1 := le_antisymm (by omega) (one_le_pow₀ hs)
      simp [eq]

theorem scale (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) (s : ℕ) (hs : 1 ≤ s) :
    s^2 ≤ level ρ (dim u s) ∧ level ρ (dim u s) ≤ dim u s := by
  have hm := (dim_bounds (u := u) s hs).1
  constructor
  · apply Nat.le_floor
    rw [Nat.cast_pow,← Real.rpow_natCast]
    apply (Real.rpow_le_rpow_of_exponent_le (x := (s:ℝ)) (by exact_mod_cast hs)
      (by exact_mod_cast hu.le : ((2:ℕ):ℝ) ≤ (u:ℝ)*ρ)).trans
    rw [Real.rpow_natCast_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) hr.le
  · have hd : 1 ≤ (dim u s:ℝ) := by exact_mod_cast (one_le_pow₀ hs).trans hm
    have e := Real.rpow_le_rpow_of_exponent_le hd hr'.le
    rw [Real.rpow_one] at e
    unfold level
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (dim u s:ℝ)^ρ)).trans e

theorem absorbs (h : ∀ i, (i+n i+2)^2 ≤ d i) : Gap (fun i => 2*n i) d := by
  have cost (i : ℕ) : 2*n i + (Nat.clog 2 (i+2))^2 ≤ d i := by
    have e : Nat.clog 2 (i+2) ≤ i+2 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      (Nat.lt_pow_self (by decide)).le
    apply le_trans _ (h i)
    nlinarith [Nat.pow_le_pow_left e 2]
  exact ⟨Eventually.of_forall fun i => le_trans (Nat.le_add_right _ _) (cost i),
    square_superlog fun i => by change _ ≤ d i - 2*n i; have := cost i; omega⟩

theorem parameters (hr : 0 < ρ) (hr' : ρ < 1) :
    ∃ u : ℚ, 1/ρ < (u:ℝ) ∧
      Superlog (fun i => shortDim u (i,0)) ∧
      Superlog (fun i => level ρ (shortDim u (i,0))) ∧
      ∀ n : ℕ → ℕ,
        let d := fun i => longDim u false (i,n i)
        Gap (fun i => 2*n i) (fun i => d i^2) ∧
        Gap (fun i => 2*n i) (fun i => 2*d i) ∧
        Gap (fun i => 2*n i) (fun i => level ρ (d i)) := by
  obtain ⟨u,h⟩ := exists_nat_gt (2/ρ)
  have hu := (div_lt_iff₀ hr).mp h
  have small (i : ℕ) := scale hr hr' hu (Nat.clog 2 (i+2))
    (Nat.clog_pos (by decide) (by omega))
  refine ⟨u,?_,square_superlog (fun i => (small i).1.trans (small i).2),
    square_superlog (fun i => (small i).1),?_⟩
  · rw [Rat.cast_natCast,div_lt_iff₀ hr]
    linarith
  intro n d
  have lo (i : ℕ) : (i+n i+2)^2 ≤ level ρ (d i) ∧ level ρ (d i) ≤ d i :=
    scale hr hr' hu _ (by omega)
  have hdim (i : ℕ) := (lo i).1.trans (lo i).2
  exact ⟨absorbs fun i => (hdim i).trans (Nat.le_self_pow (by decide) _),
    absorbs fun i => (hdim i).trans (by omega),absorbs fun i => (lo i).1⟩
end CompactFE.Target
