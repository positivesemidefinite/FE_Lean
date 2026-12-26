module
public import FE.RationalWeight
@[expose] public section


/-! Approximate complete integer fibres. The truncation here is internal to
the calculation of the probabilities and can exceed the decoding window. -/
noncomputable section
namespace CompactFE.Approx
open Real
set_option maxHeartbeats 1750000
variable {d R : ℕ}

def places (R : ℕ) := R + Nat.clog 2 (48*R^3)

theorem places_error (R : ℕ) :
    48*(R:ℝ)^3*(1/2:ℝ)^(places R) ≤ (1/2:ℝ)^R := by
  have b : 48*(R:ℝ)^3 ≤ (2:ℝ)^(Nat.clog 2 (48*R^3)) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (48*R^3)
  rw [places,pow_add,mul_left_comm,one_div_pow]
  simp only [one_div_pow]
  exact mul_le_of_le_one_right (by positivity : 0 ≤ 1/(2:ℝ)^R)
    (show 48*(R:ℝ)^3*(1/(2:ℝ)^(Nat.clog 2 (48*R^3))) ≤ 1 by rw [← mul_div_assoc,mul_one]; exact (div_le_one (by positivity)).mpr b)

def partialSum (d R : ℕ) (r : ZMod (modulus d)) (z : ℕ → ℤ) : ℚ :=
  ∑ t ∈ Finset.range R, if (z t : ZMod (modulus d)) = r then approx d (places R) (z t).natAbs else 0

def part (d : ℕ) (r : ZMod (modulus d)) (z : ℤ) :=
  if (z : ZMod (modulus d)) = r then weight d z else 0

theorem half (hd : 0 < d) (hR : d^2 ≤ R) (r : ZMod (modulus d)) (z : ℕ → ℤ)
    (hz : ∀ t, t ≤ (z t).natAbs ∧ (z t).natAbs ≤ t+1) :
    let f := fun t => part d r (z t)
    let a := (partialSum d R r z : ℝ)
    Summable f ∧ 0 ≤ a ∧ a ≤ ∑' i, f i ∧ (∑' i, f i) ≤ a + 3*(1/2:ℝ)^R := by
  intro f a
  have hn (i) : 0 ≤ f i := by
    unfold f part; split <;> simp [weight,(Real.exp_pos _).le]
  have far (i) : ‖f (i+R)‖ ≤ (1/2:ℝ)^(i+R) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hn _)]
    unfold f part
    split
    · have h := (hz (i+R)).1
      refine (weight_far hd (t := (z (i+R)).natAbs) ?_ (by omega)).trans ?_
      · rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,Int.cast_abs,sq_abs]
      · rw [← pow_add]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    · positivity
  have hs : Summable f := by
    apply (summable_nat_add_iff R).mp
    have hg : Summable fun i : ℕ => (1/2:ℝ)^(i+R) := by
      simp only [pow_add]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
    exact hg.of_norm_bounded far
  let g (t : ℕ) : ℝ := if (z t : ZMod (modulus d)) = r then (approx d (places R) (z t).natAbs : ℝ) else 0
  have eq : a = ∑ t ∈ Finset.range R, g t := by simp [a,partialSum,g,apply_ite]
  have good (t : ℕ) (ht : t ∈ Finset.range R) :
      0 ≤ g t ∧ g t ≤ f t ∧ f t ≤ g t + 48*(R:ℝ)^2*(1/2:ℝ)^places R := by
    unfold g f part
    split
    · obtain ⟨l,m,u⟩ := weight_bounds hd (places R) (z t).natAbs (z := z t) rfl
      have hh := (hz t).2.trans (Finset.mem_range.mp ht)
      refine ⟨l,m,u.trans ?_⟩
      gcongr
    · exact ⟨le_rfl,le_rfl,by positivity⟩
  refine ⟨hs,?_⟩
  rw [eq,← hs.sum_add_tsum_nat_add R]
  refine ⟨Finset.sum_nonneg fun t ht => (good t ht).1,
    le_add_of_le_of_nonneg (Finset.sum_le_sum fun t ht => (good t ht).2.1)
      (tsum_nonneg fun _ => hn _),?_⟩
  have h := Finset.sum_le_sum (s := Finset.range R) fun t ht => (good t ht).2.2
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  linarith [(abs_le.mp (tail R f far)).2,places_error R]

def lower (d R : ℕ) (r : ZMod (modulus d)) : ℚ :=
  partialSum d R r (fun i => i) + partialSum d R r (fun i => -(i+1 : ℤ))

theorem fibre_bounds (hd : 0 < d) (hR : d^2 ≤ R) (r : ZMod (modulus d)) :
    0 ≤ (lower d R r:ℝ) ∧ (lower d R r:ℝ) ≤ fibre d r ∧
    fibre d r ≤ (lower d R r:ℝ) + 6*(1/2:ℝ)^R := by
  obtain ⟨s,a,b,c⟩ := half hd hR r (fun i => i) (by intro i; simp)
  obtain ⟨t,x,y,z⟩ := half hd hR r (fun i => -(i+1 : ℤ)) (by intro i; dsimp -failIfUnchanged; omega)
  change 0 ≤ _ ∧ _ ≤ ∑' i, part d r i ∧ (∑' i, part d r i) ≤ _
  rw [tsum_of_nat_of_neg_add_one (f := part d r) s t,lower,Rat.cast_add]
  exact ⟨add_nonneg a x,add_le_add b y,by linarith⟩

end CompactFE.Approx
