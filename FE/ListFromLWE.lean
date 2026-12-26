module
public import FE.ListBudget
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Lemma 3.3 and the pad comparison of Section 3.3. One sampler works
for every list length at a given dimension. The sampler tape of each
row is fresh and the key is shared. -/
noncomputable section
namespace CompactFE.Binary
open Cryptography Complexity Filter LearningDnf.ManyKeys Modular
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {ρ : ℝ} {d p B : ℕ}

def ForLists (d p B : ℕ) (f : Str (coins d) → Vec (modulus d) (p+1)) :=
  ∀ (J : Type) [Fintype J], Fintype.card J ≤ 2^(B/16) →
    Indist (2^(B/4) + price (modulus d) p (Fintype.card J)) (1/(2:ℝ)^(B/4)/2)
      (batch J (law f)) (unif _)

theorem at_scale (hd : 0 < d) (m : samples d = p+1) (hq : modulus d = d^8)
    (big : 8 ≤ B) (small : B ≤ d) (hc : coeff d ≤ 2^(B/16))
    (hard : (experiment d hd).DecisionHard (2^B) (1/(2:ℝ)^B)) :
    ∃ f : Str (coins d) → Vec (modulus d) (p+1), bounded d f ∧ ForLists d p B f := by
  have hg : ∃ f : Str (coins d) → Vec (modulus d) (p+1),
      Close (samplingLoss d) (law f) (noise (errors d hd) (p+1)) ∧ bounded d f := by
    rw [← m]
    exact ⟨Interval.sampler hd,Interval.residue_good hd,Interval.sum_support hd⟩
  obtain ⟨f,hf,hb⟩ := hg
  refine ⟨f,hb,?_⟩
  intro J _ hr
  have hp : 3*(d*ell d) ≤ p := by unfold samples at m; ring_nf at m; omega
  have low : (lwe (modulus d) d (p+1) (errors d hd)).DecisionHard (2^B) (1/(2:ℝ)^B) := by
    rw [← m]; exact hard
  have c : (modulus d:ℝ)^d ≤ 4*(1/(2:ℝ)^(d*ell d))^2*2^p := by
    rw [modulus,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm (ell d) d]
    exact le_trans (by linarith [show 0 < (2:ℝ)^(d*ell d) by positivity])
      (Pke.two_mul_two_pow_le hp)
  have he : 0 < ell d := by by_contra! h; simp [samples,Nat.eq_zero_of_le_zero h] at m
  have first := (approximate _ J hf).indist.trans
    (common_secret _ J (symmetric hd) low (room m hq big hc hr) (by positivity) c)
  exact first.mono le_rfl ((le_div_iff₀' (by norm_num : (0:ℝ)<2)).mpr (loss_bound big small he hc hr))

theorem list_from_lwe (hr : 0 < ρ) (hr' : ρ < 1) (lwe : Assumption21 ρ) :
    ∀ᶠ i : ℕ in atTop,
      let d := 4^i
      let p := samples d - 1
      0 < p ∧ ∃ f : Str (coins d) → Vec (modulus d) (p+1),
        bounded d f ∧ ForLists d p (level ρ d) f := by
  filter_upwards [lwe,lower hr,reserve hr coeff_poly,eventually_ge_atTop 4] with i h b c hi
  have big : 8 ≤ level ρ (4^i) := (by nlinarith : 8 ≤ i^2).trans b
  have he : ell (4^i) = 16*i := by
    change 8 * Nat.log 2 ((2^2)^i) = _
    rw [← pow_mul,Nat.log_pow (by decide)]
    ring
  have hm : 2 ≤ samples (4^i) := by unfold samples; rw [he]; exact le_trans (by omega : 2 ≤ 16*i) (Nat.le_mul_of_pos_left _ (by positivity))
  exact ⟨by omega,at_scale (by positivity) (by omega) (Interval.power_mod i)
    big (upper hr' (by exact Nat.one_le_pow _ _ (by decide))) c h⟩

theorem split_from_lwe (hr : 0 < ρ) (hr' : ρ < 1) (lwe : Assumption21 ρ) :
    ∀ᶠ i : ℕ in atTop,
      let d := 4^i
      let p := samples d - 1
      let B := level ρ d
      ∀ (A : Type) [Fintype A] (T b μ C cost S : ℕ),
      Fintype.card (Addr A T b) ≤ 2^(B/16) → S + cost + 2 + 1 ≤ B/4 →
      Identity p (modulus d) T b μ C cost →
      Nonempty (SplitGenerator T b μ C Unit (Fin p) A S) := by
  filter_upwards [list_from_lwe hr hr' lwe,eventually_ge_atTop 1] with i hi hi'
  intro d p B A _ T b μ C cost S haddr hlevel I
  obtain ⟨hp,f,hf,hs⟩ := hi
  let a : Fin p := ⟨0,hp⟩
  have hg := random_given a i hi' hf (hs (Addr A T b) haddr) (S := S + cost + 2 + 1)
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hlevel) _) (by
      rw [add_halves]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hlevel))
  let Ω := LearningDnf.Coins.of (Coins (modulus d) p (coins d) (Addr A T b))
  exact Modular.split_generator I Ω (view a f) (fun ω => ω.1.1) hg
end CompactFE.Binary
