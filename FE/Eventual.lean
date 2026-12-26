module
public import FE.Geometry
@[expose] public section
set_option backward.isDefEq.respectTransparency false


namespace CompactFE.Arrays
open Modular Filter Shared
open Dynamic.Construction (beats_poly)
set_option maxHeartbeats 4200000
variable {n m i : ℕ}

theorem ell_power (i : ℕ) : ell (4^i) = 16*i := by
  unfold ell
  rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, Nat.log_pow (by decide : 1 < 2)]
  ring

theorem geometry (C : ℕ) : ∀ᶠ m : ℕ in atTop,
    Geometry (2^m) (2^C * (2^m)^11) (ell (4^((2^m)^12))) := by
  filter_upwards [eventually_ge_atTop (12*2^C+10),
    beats_poly (show PolyBounded fun m => 3301*(C+m*11)^5 by fun_prop),
    beats_poly (show PolyBounded fun m => 12*m+10 by fun_prop)] with m h hp hs
  have n : 512 ≤ 2^m := le_trans (by decide : 512 ≤ 2^9) (Nat.pow_le_pow_right (by decide) (by omega))
  have e : (2^C * (2^m)^11).log2 = C+m*11 := by
    rw [← pow_mul,← pow_add,Nat.log2_eq_log_two,Nat.log_pow (by decide : 1 < 2)]
  have l : C+m*11 ≤ (C+m*11)^5 := Nat.le_self_pow (by decide) _
  have lx : 12*m+4 ≤ (C+m*11)^5 := by
    have := Nat.pow_le_pow_right (by omega : 0 < C+m*11) (by decide : 2 ≤ 5)
    have hmin : 10 ≤ m := (by omega)
    nlinarith
  have long : Le (16*(2^m)^12) (12*m+4) := ((Le.pow2 4).mul ((Le.pow2 m).sq 12)).mono (by omega)
  rw [ell_power]
  constructor
  · exact n
  · unfold ratio players
    rw [e,← pow_add,← pow_mul 2 ((2^m)^11) 2]
    apply Nat.pow_le_pow_right (by decide)
    have h₁ : 12 * (2 ^ C * (2 ^ m)^11 / (C+m*11)) ≤ (2^m)^11 := by
      have hh := Nat.div_mul_le_self (2^C*(2^m)^11) (C+m*11)
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos C)
      rw [← mul_assoc,mul_comm (2^C) 12]
      exact (Nat.mul_le_mul_right _ (by omega : 12*2^C ≤ C+m*11)).trans
        ((mul_comm ..).le.trans hh)
    have h₂ : 2^m ≤ (2^m)^11 := Nat.le_self_pow (by decide) _
    omega
  · unfold players; rw [e]; exact (Le.pow2 _).mono hp
  · unfold expansion; rw [e]; exact (Le.pow2 _).mono (by omega)
  · rw [e]; exact long.mono lx
  · exact long.mono (by omega)
  · exact ((Le.self 8).mul ((Le.pow2 m).sq 9)).mono (by omega)
  · exact ((Le.pow2 m).sq 3).succ.mono (by omega)

theorem pointers (h : 512 ≤ n) :
    Le (samples (4^(n^12))-1) (arity n * height n) := by
  rw [show arity n * height n = 8*(n^12) by unfold arity height; ring]
  unfold samples
  rw [ell_power,show (4:ℕ) = 2^2 by decide,← pow_mul]
  have hi : 512 ≤ n^12 := h.trans (Nat.le_self_pow (by decide) _)
  apply Le.down _ (Nat.sub_le _ 1)
  exact (((Le.pow2 2).mul (Le.pow2 (2*n^12)).succ).mul ((Le.pow2 4).mul (Le.self _))).mono (by omega)

theorem power_bound (a : ℕ) : ∀ᶠ n : ℕ in atTop, a * n^12 ≤ 2^(n^11) := by
  filter_upwards [beats_poly (show PolyBounded fun n => a*n^12 by fun_prop)] with n h
  exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _))

end CompactFE.Arrays
