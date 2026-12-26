module
public import FE.Window
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Explicit powers for the two table scales. The same geometry
accommodates every table length N below the bound in 'covers'. -/
namespace CompactFE.Arrays
open Modular Filter
set_option maxHeartbeats 4200000
variable {n C d x K r w : ℕ}

def arity (n : ℕ) := n^3
def height (n : ℕ) := 8*n^9

structure Geometry (n x d : ℕ) : Prop where
  large : 512 ≤ n
  first : ratio x ≤ (2^(n^11))^2
  k : Le (players x) n
  u : Le (expansion x) n
  level : d ≤ 2^x.log2^5
  scale : Le d n
  length : Le (height n) n
  fan : Le (arity n + 1) n

theorem Le.log {a t : ℕ} (h : Le a t) : a.log2 ≤ t := by
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_mono_right h).trans_eq (Nat.log_pow (by decide : 1 < 2) _)

namespace Geometry
variable (h : Geometry n x d)
include h

theorem depth : Le (teams x (arity n) (height n) d) (2*n^3) := by
  have hn := h.large
  have a : 3*n+2 ≤ n^3 := by
    have e : n^2 ≤ n^3 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  exact (h.scale.succ.mul (h.length.mul ((Le.pow2 _).mul h.k)).succ).mono (by unfold arity; omega)

theorem bound : teams x (arity n) (height n) d ≤ 2^(n^11) := by
  have hn := h.large
  exact h.depth.mono ((absorb (by omega : 100 ≤ n) (by decide : 2 ≤ 100) (by decide : 3 < 11)))

theorem log : 256*((teams x (arity n) (height n) d + teams x (arity n) (height n) d).log2+2)^3 ≤ n^11 := by
  have hn := h.large
  have a := (h.depth.add h.depth).log
  rw [max_self] at a
  have b : 3 ≤ n^3 := le_trans (by omega : 3 ≤ n) (Nat.le_self_pow (by decide) _)
  have e := Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (n := (teams x (arity n) (height n) d +
    teams x (arity n) (height n) d).log2+2) (by omega : _ ≤ 3*n^3) 3)
  rw [mul_pow,← mul_assoc,← pow_mul] at e
  have hh : 256*3^3 ≤ n^2 := by nlinarith
  exact e.trans ((Nat.mul_le_mul_right _ hh).trans_eq (pow_add ..).symm)

theorem growth_bound :
    Le (growth (players x) (expansion x) (arity n) ^ height n) (n^11) := by
  have hn := h.large
  unfold growth; rw [add_comm 1]
  apply ((h.u.mul (h.k.mul h.fan).succ).sq _).mono
  unfold height
  calc _ ≤ (4*n)*(8*n^9) := Nat.mul_le_mul_right _ (by omega)
       _ = 32*n^10 := by ring
       _ ≤ n^11 := absorb (by omega) (by decide) (by decide)

theorem ratio_bound : Le (ratio x) (n^11*2) := by
  unfold Le; rw [pow_mul]; exact h.first

theorem digest : digestSize x (arity n) (height n) d 1 ≤ (2^(n^11))^5 := by
  have hn := h.large
  have big : n ≤ n^11 := Nat.le_self_pow (by decide) _
  rw [← pow_mul]
  exact (h.scale.succ.mul ((h.ratio_bound.mul (Le.self 1)).mul h.growth_bound)).mono (by omega)

theorem covers {N : ℕ} (a : Le N w) (b : n^11*3 + (1+w) ≤ x) :
    width x (arity n) (height n) (2*N) ≤ 2^x :=
  ((h.ratio_bound.mul ((Le.pow2 1).mul a)).mul h.growth_bound).mono (by omega)

end Geometry

end CompactFE.Arrays
