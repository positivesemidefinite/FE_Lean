module
public import FE.Rounding
public import Mathlib.Analysis.Real.Pi.Bounds
@[expose] public section


/-! A finite sampling bound for the precise residue law of Assumption 2.1.
It holds without any assumption about the size of the modulus. -/
noncomputable section
namespace CompactFE
open Cryptography Complexity
open scoped Classical
variable {d : ℕ}

def clip (d : ℕ) : Finset (ZMod (modulus d)) :=
  (Finset.Icc (-(d:ℤ)^2) ((d:ℤ)^2-1)).image (fun z : ℤ => (z : ZMod (modulus d)))

theorem clip_strict (d : ℕ) : (clip d).card ≤ 2*d^2 := by
  apply Finset.card_image_le.trans
  rw [Int.card_Icc]
  rw [← Nat.cast_pow]; omega

theorem clip_size (d : ℕ) : (clip d).card ≤ 2*d^2+1 := (clip_strict d).trans (by omega)

theorem denom (hd : 0 < d) : 1 ≤ ∑ r, fibre d r := by
  let g := fun z : ℤ => if (z : ZMod (modulus d)) = 0 then weight d z else 0
  have hn (z) : 0 ≤ g z := by unfold g; split_ifs <;> simp [weight,(Real.exp_pos _).le]
  have s : Summable g := (weight_summable hd).of_nonneg_of_le hn fun z => by
    unfold g; split_ifs <;> simp [weight,(Real.exp_pos _).le]
  have a : 1 ≤ fibre d 0 := by
    simpa [fibre,g,weight] using (s.le_tsum 0 (fun z _ => hn z))
  exact a.trans (Finset.single_le_sum (fun r _ => fibre_nonneg d r) (Finset.mem_univ _))

theorem weight_far (hd : 0 < d) {z : ℤ} {t : ℕ} (sq : (z:ℝ)^2 = (t:ℝ)^2)
    (ht : d^2 ≤ t) : weight d z ≤ (1/2:ℝ)^(d^2) * (1/2:ℝ)^t := by
  have he : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  have ht' : (d:ℝ)^2 ≤ (t:ℝ) := by exact_mod_cast ht
  rw [← pow_add]
  apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le he (d^2+t))
  rw [weight,sq,← Real.exp_nat_mul,Real.exp_le_exp,div_le_iff₀ (by positivity)]
  push_cast
  have h := mul_le_mul ht' (show (d:ℝ)^2 + t ≤ 2*t by linarith) (by positivity) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg (t:ℝ))]

theorem finite_tail (hd : 0 < d) :
    (errors d hd).pr (· ∉ clip d) ≤ 4 * (1/2:ℝ)^(d^2) := by
  let s := Finset.univ.filter fun r => r ∉ clip d
  let H := fun (r : ZMod (modulus d)) (z : ℤ) =>
    if (z : ZMod (modulus d)) = r then weight d z else 0
  let f := fun z : ℤ => ∑ r ∈ s, H r z
  have hn (z) : 0 ≤ f z := by
    apply Finset.sum_nonneg
    intro r _
    unfold H
    split_ifs <;> simp [weight,(Real.exp_pos _).le]
  have hs (r) : Summable (H r) := by
    apply (weight_summable hd).of_nonneg_of_le
    · intro z; unfold H; split_ifs <;> simp [weight,(Real.exp_pos _).le]
    · intro z; unfold H; split_ifs <;> simp [weight,(Real.exp_pos _).le]
  have large (z : ℤ) (hz : (z : ZMod (modulus d)) ∈ s) : (d:ℤ)^2 ≤ |z| := by
    by_contra! h
    exact (Finset.mem_filter.mp hz).2
      (Finset.mem_image.mpr ⟨z,Finset.mem_Icc.mpr
        ⟨(abs_lt.mp h).1.le,by have := (abs_lt.mp h).2; omega⟩,rfl⟩)
  let g := fun m : ℕ => (1/2:ℝ)^(d^2)*(1/2:ℝ)^m
  have far (z : ℤ) : f z ≤ g z.natAbs := by
    simp only [f,H,Finset.sum_ite_eq]
    split_ifs with h
    · apply weight_far hd
      · simp
      · have ha := large z h; rw [← Int.natCast_natAbs] at ha; exact_mod_cast ha
    · unfold g; positivity
  have h₁ (m : ℕ) : f m ≤ g m := by simpa using far (m:ℤ)
  have h₂ (m : ℕ) : f (-(m+1 : ℤ)) ≤ g m := by
    refine (far _).trans ?_
    have e : (-(m+1 : ℤ)).natAbs = m+1 := by omega
    rw [e]
    unfold g
    rw [pow_succ (1/2:ℝ) m]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (by norm_num)) (by positivity)
  have sg : Summable g :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _
  have s₁ := sg.of_nonneg_of_le (fun m : ℕ => hn m) h₁
  have s₂ := sg.of_nonneg_of_le (fun m : ℕ => hn (-(m+1 : ℤ))) h₂
  have total : (∑' m, g m) = (1/2:ℝ)^(d^2)*2 := by
    unfold g; rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have bound : (∑ r ∈ s, fibre d r) ≤ 4 * (1/2:ℝ)^(d^2) := by
    rw [show (∑ r ∈ s, fibre d r) = ∑' z, f z from
      (Summable.tsum_finsetSum (f := H) (s := s) (fun r _ => hs r)).symm]
    rw [tsum_of_nat_of_neg_add_one (f := f) s₁ s₂]
    apply (add_le_add (s₁.tsum_le_tsum h₁ sg) (s₂.tsum_le_tsum h₂ sg)).trans
    rw [total]
    exact le_of_eq (by ring)
  rw [Law.pr_eq_sum]
  simp only [errors, Law.mass_ofFinset, Finset.mem_univ, if_true, ← Finset.sum_div]
  exact (div_le_self (Finset.sum_nonneg (fun r _ => fibre_nonneg d r)) (denom hd)).trans bound
end CompactFE
