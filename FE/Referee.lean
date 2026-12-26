module
public import FE.MaskScale
public import LearningDnf.Identity.Masks
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Scale selection for U.2. Adapted from the exact referee argument of
N73, with room for one disjoint set of new masks per bit of precision. -/
noncomputable section
namespace CompactFE.Modular
open Pke Filter Finset Function Pke.NormalForm Pke.NormalForm.Retire
open LearningDnf.Identity LearningDnf.Identity.Masks
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 24576

def Referee (q k lam f U : ℕ) :=
  ∃ l' ≤ lam * U, ∃ B : V lam →ₗ[F2] (Fin k × Fin f → F2) →ₗ[F2] V l',
  ∃ B' : V f →ₗ[F2] (Fin lam ⊕ Fin l' → F2) →ₗ[F2] V (lam*U), RingRef q B B'

def players (s : ℕ) := 2 ^ (3301 * s.log2^5)
def expansion (s : ℕ) := 2 ^ (s.log2^5 + (s.log2^5+1))
def ratio (s : ℕ) := 2 ^ (12 * (s / s.log2)) * players s

theorem exact_referees : ∀ᶠ l : ℕ in atTop, ∀ d ≤ 2 ^ l.log2 ^ 5,
    ∀ f lam, 0 < f → ratio l * f ≤ lam → lam ≤ 2 ^ l →
      Referee (2^d) (players l) lam f (expansion l) := by
  unfold ratio expansion players
  filter_upwards [eventually_mul_log_pow_le 1 0 6, tendsto_log2.eventually_ge_atTop 300] with l six big
  rw [one_mul, add_zero, ← Nat.log2_eq_log_two] at six
  have hi : l < 2 ^ (l.log2 + 1) := Nat.lt_log2_self
  generalize l.log2 = s at *
  have lo : s * s * s ≤ l := le_trans (le_of_eq (by ring)) ((Nat.pow_le_pow_right (by omega) (show 3 ≤ 6 by omega)).trans six)
  have y1 : s ≤ s ^ 5 := Nat.le_self_pow (by omega) s
  have y2 : s ^ 5 ≤ l / s := (Nat.le_div_iff_mul_le (by omega)).2 six
  have y3 : s ^ 5 * 2 ≤ l := (Nat.mul_le_mul_left _ (by omega)).trans six
  have side := @side s l
  generalize s ^ 5 = y at *
  intro d hd f lam hf low up
  have single : 8 * (32 * 2 ^ (1064 * y)) ^ 3 + 8 * (32 * 2 ^ (1064 * y) * (2 * l)) ^ 2 ≤ 2 ^ (3300 * y) := by
    have a : 32 * 2 ^ (1064 * y) ≤ 2 ^ (1065 * y) := (pow_add 2 5 _).ge.trans (two_pow_le (by omega))
    have b : 2 * l ≤ 2 ^ (2 * y) := le_trans (by rw [pow_succ]; omega) (two_pow_le (show s + 1 + 1 ≤ _ by omega))
    have c := (pow_le_pow_mul a 3).trans (two_pow_le (show _ ≤ 3299 * y by omega))
    have d := (pow_le_pow_mul ((Nat.mul_le_mul a b).trans (pow_add ..).ge) 2).trans (two_pow_le (show _ ≤ 3299 * y by omega))
    have e := two_pow_le (show 3299 * y + 4 ≤ 3300 * y by omega)
    rw [pow_add] at e
    omega
  have players := (Nat.mul_le_mul hd single).trans ((pow_add ..).ge.trans
    (two_pow_le (show y + 3300*y ≤ 3301*y by omega)))
  have kp := Nat.two_pow_pos (3301 * y)
  have γp := Nat.two_pow_pos (1064 * y)
  generalize 2 ^ (3301 * y) = k at *
  generalize 2 ^ (1064 * y) = γ at *
  rw [mul_assoc] at low
  have kf : k * f ≤ lam := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans low
  have pos : 1 ≤ lam := (Nat.mul_pos kp hf).trans_le kf
  have up' := up.trans (two_pow_le (show l ≤ 2 * l by omega))
  have more : lam + 2 ^ y * lam ≤ 2 ^ (y + 1) * lam := by
    have : lam ≤ 2 ^ y * lam := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    rw [pow_succ, mul_right_comm]; omega
  have top : lam + 2 ^ y * lam ≤ 2 ^ (2 * l) :=
    more.trans ((Nat.mul_le_mul_left _ up).trans ((pow_add ..).ge.trans (two_pow_le (by omega))))
  obtain ⟨B, hB⟩ := (side big lo hi pos up' low (I := Fin lam) (J := Fin k × Fin f) (L := Fin (2 ^ y * lam))
    (by simp) (by simp) (by simp)).1
  obtain ⟨B', hB'⟩ := (side (X := lam + 2 ^ y * lam) big lo hi (by omega) top (low.trans (Nat.le_add_right ..))
    (I := Fin lam ⊕ Fin (2 ^ y * lam)) (J := Fin f) (L := Fin (lam * 2 ^ (y + (y + 1)))) (by simp)
    ((Fintype.card_fin f).le.trans (Nat.le_mul_of_pos_left _ kp))
    ((Nat.mul_le_mul_left _ more).trans (le_of_eq (by rw [Fintype.card_fin, pow_add 2 y (y + 1)]; ring)))).2
  refine ⟨_, (mul_comm ..).le.trans (Nat.mul_le_mul_left _ (two_pow_le (by omega))), B, B',
    lift_referee (q := 2^d) rfl (n := 2*l) (by omega) (by omega) (hB.isMonomialMask γp)
      (hB'.isMonomialMask γp) ?_ ?_ ?_⟩
  · simpa using kf.trans up'
  · simpa using top
  · rw [Fintype.card_fin]; exact players
end CompactFE.Modular
