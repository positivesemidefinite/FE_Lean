module
public import FE.RationalPi
public import FE.Gaussian
@[expose] public section


/-! Approximate exp once per dimension and raise it to an integer power.
All rounded values are lower bounds, so discarded mass has one sign. -/
noncomputable section
namespace CompactFE.Approx
open Real
set_option maxHeartbeats 1500000
variable {d : ℕ}

def series (p : ℕ) (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (p+1), x^j / (j.factorial : ℚ)

theorem series_bound (p : ℕ) (x : ℚ) (hx : |(x:ℝ)| ≤ 1/2) :
    |Real.exp (x:ℝ) - series p x| ≤ (1/2:ℝ)^p := by
  unfold series
  simp only [Rat.cast_sum,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast]
  have h := Real.exp_bound (show |(x:ℝ)| ≤ 1 by linarith) (Nat.succ_pos p)
  apply h.trans
  have hf : (1:ℝ) ≤ (p+1).factorial := by exact_mod_cast Nat.factorial_pos _
  have f : (((p+1).succ:ℕ):ℝ) / ((p+1).factorial * ((p+1:ℕ):ℝ)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx (p+1)) f (by positivity)
    (by positivity)).trans (by rw [pow_succ]; linarith)

def base (d p : ℕ) : ℚ :=
  max 0 (series p (-upperPi p / (8*(d:ℚ)^2)) - unit p)

theorem base_bounds (h : 0 < d) (p : ℕ) :
    let a := Real.exp (-π / (8*(d:ℝ)^2))
    0 ≤ (base d p : ℝ) ∧ (base d p : ℝ) ≤ a ∧
    a ≤ (base d p : ℝ) + 6*(1/2:ℝ)^p := by
  let x : ℚ := -upperPi p / (8*(d:ℚ)^2)
  let y := -π / (8*(d:ℝ)^2)
  have ex : (x:ℝ) = -(upperPi p:ℝ) / (8*(d:ℝ)^2) := by simp [x]
  have hd : (1:ℝ) ≤ d := by exact_mod_cast h
  obtain ⟨hl,hu,he⟩ := pi_bounds p
  have hx : |(x:ℝ)| ≤ 1/2 := by
    rw [abs_le,ex,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    constructor <;> nlinarith [Real.pi_pos]
  have hy : (x:ℝ) ≤ y := by
    rw [ex]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have dn : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr (by unfold y; refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity); linarith [Real.pi_pos])
  have gap : y - (x:ℝ) ≤ 4*(1/2:ℝ)^p := by
    unfold y; rw [ex,← sub_div,div_le_iff₀ (by positivity)]
    have hh : (1:ℝ) ≤ (d:ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (1/2:ℝ)^p by positivity)]
  have low := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((x:ℝ)-y)) (Real.exp_pos y).le
  rw [← Real.exp_add,add_sub_cancel] at low
  have g := mul_le_of_le_one_left (sub_nonneg.mpr hy) dn
  have err := abs_le.mp (series_bound p x hx)
  change 0 ≤ (base d p : ℝ) ∧ (base d p : ℝ) ≤ Real.exp y ∧ Real.exp y ≤ _
  rw [show base d p = max 0 (series p x - unit p) from rfl, Rat.cast_max,Rat.cast_zero,
    Rat.cast_sub,unit_cast]
  refine ⟨le_max_left _ _,max_le (Real.exp_pos _).le ?_,?_⟩
  · linarith [Real.exp_le_exp.mpr hy]
  · nlinarith [le_max_right (0:ℝ) ((series p x:ℝ) - (1/2:ℝ)^p)]

theorem powers {x y e : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) (he : y ≤ x+e) (n : ℕ) :
    y^n ≤ x^n + n*e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have b := mul_le_mul_of_nonneg_right ih (hx.trans h)
    have c := mul_le_of_le_one_right (show 0 ≤ (n:ℝ)*e from mul_nonneg (by positivity) (by linarith)) hy
    have d := mul_le_of_le_one_left (sub_nonneg.mpr h) (pow_le_one₀ hx (h.trans hy) (n := n))
    nlinarith

def approx (d p t : ℕ) := (base d p)^(8*t^2)

theorem weight_bounds (h : 0 < d) (p t : ℕ) {z : ℤ} (hz : z.natAbs = t) :
    0 ≤ (approx d p t : ℝ) ∧ (approx d p t : ℝ) ≤ weight d z ∧
      weight d z ≤ (approx d p t : ℝ) + 48*(t:ℝ)^2*(1/2:ℝ)^p := by
  obtain ⟨hx,hy,he⟩ := base_bounds h p
  have eq : weight d z = Real.exp (-π / (8*(d:ℝ)^2))^(8*t^2) := by
    rw [weight,← Real.exp_nat_mul,← hz]
    congr 1
    push_cast
    rw [← Int.cast_natCast (R := ℝ) z.natAbs, Int.natCast_natAbs, Int.cast_abs, sq_abs]
    ring
  rw [eq,approx,Rat.cast_pow]
  refine ⟨pow_nonneg hx _,pow_le_pow_left₀ hx hy _,?_⟩
  apply (powers hx hy (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr Real.pi_pos.le) (by positivity))) he (8*t^2)).trans
  push_cast
  exact le_of_eq (by ring)
end CompactFE.Approx
