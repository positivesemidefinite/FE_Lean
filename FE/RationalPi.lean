module
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.Real.Pi.Bounds
@[expose] public section


/-! Rational upper and lower bounds with an explicit dyadic error.
All sums here have length polynomial in the requested precision. -/
noncomputable section
namespace CompactFE.Approx
open Real
set_option maxHeartbeats 1000000

def unit (p : ℕ) : ℚ := (1/2:ℚ)^p

@[simp] theorem unit_cast (p : ℕ) : (unit p : ℝ) = (1/2:ℝ)^p := by
  simp [unit]

theorem tail (p : ℕ) (f : ℕ → ℝ)
    (b : ∀ i, ‖f (i+p)‖ ≤ (1/2:ℝ)^(i+p)) :
    |∑' i, f (i+p)| ≤ 2*(1/2:ℝ)^p := by
  let g (i : ℕ) := (1/2:ℝ)^(i+p)
  have hg : Summable g := by
    simp only [g,pow_add]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hs := hg.of_norm_bounded b
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.norm).trans ((hs.norm.tsum_le_tsum b hg).trans ?_)
  simp only [pow_add,tsum_mul_right]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

def arc (p : ℕ) (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range p, (-1)^j * x^(2*j+1) / ↑(2*j+1)

theorem arc_bound (p : ℕ) {x : ℚ} (h : |(x:ℝ)| ≤ 1/2) :
    |Real.arctan (x:ℝ) - arc p x| ≤ 2*(1/2:ℝ)^p := by
  have H := Real.hasSum_arctan (x := (x:ℝ)) (by rw [Real.norm_eq_abs]; linarith)
  unfold arc
  rw [← H.tsum_eq,← H.summable.sum_add_tsum_nat_add p,Rat.cast_sum]
  simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,Rat.cast_natCast,
    add_sub_cancel_left]
  apply tail p (fun j => (-1:ℝ)^j * (x:ℝ)^(2*j+1) / ↑(2*j+1))
  intro i
  simp only [Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    Nat.abs_cast]
  refine (div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ 2*(i+p)+1 by omega))).trans ?_
  exact (pow_le_pow_left₀ (abs_nonneg _) h _).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

def upperPi (p : ℕ) : ℚ :=
  min 4 (4*(arc p 2⁻¹ + arc p 3⁻¹) + 16*unit p)

theorem pi_bounds (p : ℕ) :
    π ≤ (upperPi p : ℝ) ∧ (upperPi p : ℝ) ≤ 4 ∧
    (upperPi p : ℝ) ≤ π + 32*(1/2:ℝ)^p := by
  have a := abs_le.mp (arc_bound p (x := 2⁻¹) (by norm_num))
  have b := abs_le.mp (arc_bound p (x := 3⁻¹) (by norm_num))
  have m := Real.arctan_inv_2_add_arctan_inv_3
  norm_num only [Rat.cast_inv,Rat.cast_ofNat] at a b
  unfold upperPi
  simp only [Rat.cast_min,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,unit_cast]
  refine ⟨le_min Real.pi_lt_four.le ?_,min_le_left _ _,(min_le_right _ _).trans ?_⟩ <;> linarith

end CompactFE.Approx
