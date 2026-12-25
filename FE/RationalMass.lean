module
public import FE.RationalFibre
@[expose] public section

/-! Compute integer tables by normalizing the rational lower bounds
with an upper bound on the exact normalizer. The gap, including the
integer division, is at most two units of the table denominator. -/
noncomputable section
namespace CompactFE.Approx
open Cryptography
set_option maxHeartbeats 1400000
variable {d M : ℕ}

def radius (d M : ℕ) := d^2 + Nat.clog 2 (12*modulus d*M)

def total (d R : ℕ) : ℚ := (∑ r, lower d R r) + modulus d * (6*unit R)

def quota (d M : ℕ) (r : ZMod (modulus d)) : ℚ :=
  lower d (radius d M) r / total d (radius d M) * M

def table (d M : ℕ) (r : ZMod (modulus d)) := ⌊quota d M r⌋₊

theorem quota_bound (hd : 0 < d) (M : ℕ) (r : ZMod (modulus d)) :
    0 ≤ (quota d M r:ℝ) ∧ (quota d M r:ℝ) ≤ (errors d hd).mass r * M ∧
    (errors d hd).mass r * M ≤ (quota d M r:ℝ) + 1 := by
  let R := radius d M
  let ε := 6*(1/2:ℝ)^R
  let Z := ∑ t, fibre d t
  let W := (total d R:ℝ)
  let a := (lower d R r:ℝ)
  let x := (errors d hd).mass r
  have E : 0 ≤ ε := by unfold ε; positivity
  have q : (1:ℝ) ≤ modulus d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (modulus d))
  have b (t) := fibre_bounds hd (show d^2 ≤ R from Nat.le_add_right _ _) t
  have Wdef : W = (∑ t, (lower d R t:ℝ)) + modulus d * ε := by
    simp [W,total,ε]
  have low : Z ≤ W := by
    rw [Wdef]
    have h := Finset.sum_le_sum (s := Finset.univ) fun t _ => (b t).2.2
    simpa [Z,Finset.sum_add_distrib,ε,ZMod.card] using h
  have high : W ≤ Z + modulus d * ε := by
    rw [Wdef]
    exact add_le_add_left (Finset.sum_le_sum fun t _ => (b t).2.1) _
  have small : 2 * modulus d * ε * M ≤ (1:ℝ) := by
    have hh : 12*(modulus d:ℝ)*M ≤ (2:ℝ)^R := by
      exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) (12*modulus d*M)).trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ (d^2)))
    unfold ε
    rw [one_div_pow]
    field_simp
    linarith
  have z : 1 ≤ Z := denom hd
  have wz : 0 < W := by linarith
  have hx : x = fibre d r / Z := by simp [x,errors,Law.mass_ofFinset,Z]
  have h1 : x ≤ 1 := Law.mass_le_one _ _
  have h0 : 0 ≤ x := Law.mass_nonneg _ _
  have h2 : x*Z = fibre d r := (eq_div_iff (by linarith : Z ≠ 0)).mp hx
  have ba : 0 ≤ a := (b r).1
  have l : a/W ≤ x := (div_le_iff₀ wz).mpr
    ((b r).2.1.trans (h2.symm.le.trans (mul_le_mul_of_nonneg_left low h0)))
  have g : x*W ≤ a + 2*modulus d*ε := by
    have t : fibre d r ≤ a + ε := (b r).2.2
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr low) h1,le_mul_of_one_le_left E q]
  rw [quota,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast]
  change 0 ≤ a/W*M ∧ a/W*M ≤ x*M ∧ x*M ≤ a/W*M + 1
  refine ⟨by positivity,mul_le_mul_of_nonneg_right l (by positivity),?_⟩
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ wz]
  linarith [mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α := ℝ) M)]

theorem table_bound (hd : 0 < d) (M : ℕ) (r : ZMod (modulus d)) :
    (table d M r:ℝ) ≤ (errors d hd).mass r * M ∧
    (errors d hd).mass r * M ≤ (table d M r:ℝ) + 2 := by
  obtain ⟨p,h,k⟩ := quota_bound hd M r
  have nn : 0 ≤ quota d M r := by exact_mod_cast p
  have le : (table d M r:ℝ) ≤ (quota d M r:ℝ) := by exact_mod_cast Nat.floor_le nn
  have lt : (quota d M r:ℝ) < (table d M r:ℝ) + 1 := by
    exact_mod_cast Nat.lt_floor_add_one (quota d M r)
  exact ⟨le.trans h,by linarith⟩

theorem table_le (hd : 0 < d) (M : ℕ) (r : ZMod (modulus d)) : table d M r ≤ M := by
  exact_mod_cast (table_bound hd M r).1.trans
    (mul_le_of_le_one_left (by positivity) (Law.mass_le_one _ _))

end CompactFE.Approx
