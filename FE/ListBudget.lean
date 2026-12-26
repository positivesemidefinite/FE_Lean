module
public import FE.PadBridge
public import FE.Reserve
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Quantitative estimates for the long list and modular-pad reductions.
The budget holds for every address type of the allowed cardinality. -/
noncomputable section
namespace CompactFE.Binary
open Cryptography Complexity Shared Filter Target
open scoped Classical
set_option maxHeartbeats 2600000
variable {ρ : ℝ} {d B p r : ℕ}

theorem lower (hr : 0 < ρ) : ∀ᶠ i : ℕ in atTop, i^2 ≤ level ρ (4^i) := by
  obtain ⟨u,h⟩ := exists_nat_gt (2/ρ)
  have he := (div_lt_iff₀ hr).mp h
  filter_upwards [Dynamic.Construction.beats_poly (show PolyBounded fun i => i^u by fun_prop),
    eventually_ge_atTop 1] with i hi hi'
  apply Nat.le_floor
  rw [Nat.cast_pow,← Real.rpow_natCast]
  apply (Real.rpow_le_rpow_of_exponent_le (x := (i:ℝ)) (by exact_mod_cast hi')
    (by exact_mod_cast he.le : ((2:ℕ):ℝ) ≤ (u:ℝ)*ρ)).trans
  rw [Real.rpow_natCast_mul (by positivity)]
  have t := hi.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) i)
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast t) hr.le

theorem upper (hr' : ρ < 1) (hd : 1 ≤ d) : level ρ d ≤ d := by
  have t := Real.rpow_le_rpow_of_exponent_le (x := (d:ℝ)) (by exact_mod_cast hd) hr'.le
  rw [Real.rpow_one] at t
  exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (d:ℝ)^ρ)).trans t

theorem reserve (hr : 0 < ρ) {f : ℕ → ℕ} (h : PolyBounded f) :
    ∀ᶠ i : ℕ in atTop, f (4^i) ≤ 2^(level ρ (4^i)/16) := by
  obtain ⟨c,hc⟩ := polyBounded_iff_le_pow.mp h
  filter_upwards [lower hr,eventually_ge_atTop (64*(c+1))] with i hi hbig
  apply (hc _).trans
  have hd : 2 ≤ 4^i := le_trans (by decide : 2 ≤ 4) (Nat.le_self_pow (by omega) _)
  have t : 4^i + 2 ≤ 2^(2*i+1) := by
    rw [pow_succ,pow_mul]; norm_num; omega
  apply (Nat.pow_le_pow_left t c).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  nlinarith [Nat.mul_le_mul_right i hbig]

def coeff (d : ℕ) :=
  let q := d^8
  let p := samples d - 1
  samples d + extra q p + work q (p+1) d + price q p 1

theorem coeff_poly : PolyBounded coeff := by
  unfold coeff extra work gate price samples ell
  dsimp -failIfUnchanged only
  fun_prop

theorem room (m : samples d = p+1) (hq : modulus d = d^8)
    (big : 8 ≤ B) (hc : coeff d ≤ 2^(B/16)) (hr : r ≤ 2^(B/16)) :
    2^(B/4) + price (modulus d) p r + overhead (modulus d) p d r ≤ 2^B := by
  let q := modulus d
  have bound : price q p r + overhead q p d r ≤ r*coeff d := by
    unfold q coeff
    rw [hq,m,Nat.add_sub_cancel]
    unfold price overhead
    simp only [one_mul]
    rw [← Nat.mul_add r,← Nat.mul_add r]
    apply Nat.mul_le_mul_left
    omega
  have h := bound.trans (Nat.mul_le_mul hr hc)
  rw [← pow_add] at h
  rw [add_assoc]
  apply (Nat.add_le_add (le_refl _) (h.trans (Nat.pow_le_pow_right (by decide)
    (show B/16+B/16 ≤ B/4 by omega)))).trans
  rw [← Nat.mul_two,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem loss_bound (big : 8 ≤ B) (hd : B ≤ d) (he : 0 < ell d)
    (hc : coeff d ≤ 2^(B/16)) (hr : r ≤ 2^(B/16)) :
    2 * expense d r (1/(2:ℝ)^B) ≤ 1/(2:ℝ)^(B/4) := by
  let t := (2:ℝ)^(B/16)
  have ht : 1 ≤ t := one_le_pow₀ (by norm_num)
  have h₁ : (samples d:ℝ) ≤ t := by
    unfold t; exact_mod_cast (show samples d ≤ coeff d by unfold coeff; dsimp -failIfUnchanged only; omega).trans hc
  have h₂ : (r:ℝ) ≤ t := by unfold t; exact_mod_cast hr
  have e (k) (hk : B ≤ k) : 1/(2:ℝ)^k ≤ 1/(2:ℝ)^B :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
  have hs : samplingLoss d ≤ t*(4*(1/(2:ℝ)^B)) + 1/(2:ℝ)^B := by
    rw [samplingLoss,one_div_pow]
    exact add_le_add (mul_le_mul h₁ (mul_le_mul_of_nonneg_left
      (e _ (hd.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))) (by norm_num))
      (by positivity) (by linarith)) (e _ (by omega))
  let a := 1/(2:ℝ)^B
  have hs' : expense d r a ≤ t*(t*(4*a)+a) + (t*a+a+t*a) := by
    unfold expense
    have ha : 0 ≤ a := by unfold a; positivity
    have w := mul_le_mul_of_nonneg_right h₂ ha
    exact add_le_add (mul_le_mul h₂ hs (by unfold samplingLoss; positivity) (by linarith))
      (add_le_add (add_le_add w (e _ (hd.trans (Nat.le_mul_of_pos_right _ he)))) w)
  calc
    _ ≤ 2*(t*(t*(4*a)+a)+(t*a+a+t*a)) := mul_le_mul_of_nonneg_left hs' (by norm_num)
    _ = (8*t^2+6*t+2) * a := by ring
    _ ≤ (2:ℝ)^(4+B/16+B/16) * a := by
      apply mul_le_mul_of_nonneg_right _ (by unfold a; positivity)
      rw [pow_add,pow_add]
      change _ ≤ (2:ℝ)^4*t*t
      nlinarith
    _ ≤ _ := by
      unfold a
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

end CompactFE.Binary
