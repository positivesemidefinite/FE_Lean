module
public import FE.Arithmetic
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Logarithmic bounds for the recursive circuit and cylinder counts.
All logarithms in the estimates are implemented by integer inequalities. -/
namespace CompactFE.Arrays
open Modular
set_option maxHeartbeats 3200000
variable {a b d s t u v w i r K f : ℕ}

def Le (x a : ℕ) := x ≤ 2^a
namespace Le
theorem self (a : ℕ) : Le a a := (Nat.lt_two_pow_self).le
theorem pow2 (a : ℕ) : Le (2^a) a := le_rfl
theorem mono (h : Le u a) (e : a ≤ b) : Le u b := le_trans h (Nat.pow_le_pow_right (by decide) e)
theorem down (h : Le u a) (e : v ≤ u) : Le v a := le_trans e h
theorem mul (h : Le u a) (g : Le v b) : Le (u*v) (a+b) :=
  (Nat.mul_le_mul h g).trans_eq (pow_add ..).symm
theorem sq (h : Le u a) (b : ℕ) : Le (u^b) (a*b) :=
  (Nat.pow_le_pow_left h b).trans_eq (pow_mul ..).symm
theorem add (h : Le u a) (g : Le v b) : Le (u+v) (max a b+1) := by
  have hh : u ≤ 2^(max a b) := h.mono (le_max_left _ _)
  have hg : v ≤ 2^(max a b) := g.mono (le_max_right _ _)
  unfold Le; rw [pow_succ]; omega
theorem succ (h : Le u a) : Le (u+1) (a+1) := by
  unfold Le at *
  rw [pow_succ]
  have := Nat.two_pow_pos a
  omega
end Le

theorem terms_count (d t i : ℕ) :
    Le (terms (2^d) t i) (d*(t+t)+(d+1)*i) := by
  induction i with
  | zero => rw [terms]; exact Nat.zero_le _
  | succ i ih =>
    rw [terms]
    exact (((Le.pow2 d).sq (t+t)).add ((Le.pow2 d).mul ih)).mono (by rw [Nat.mul_succ]; omega)

theorem work_count (h : Le s w) (d i : ℕ) :
    Le (work (2^d) s i) (w + i*(2*d+2*w+12)) := by
  induction i with
  | zero => simpa [work] using h
  | succ i ih =>
    rw [work]
    let he := (((Le.pow2 1).mul h).succ.mul ih.succ)
    have hw := ((ih.succ.add h).succ.add (h.add he)).succ.succ
    exact (((Le.pow2 d).mul (Le.pow2 d)).mul hw).mono (by rw [Nat.succ_mul i]; omega)

theorem gates_count (h : Le s w) (d i : ℕ) :
    Le (gates (2^d) s i) (w + i*(d+1)) := by
  induction i with
  | zero => simpa [gates] using h
  | succ i ih =>
    rw [gates]
    exact ((Le.pow2 d).mul ih.succ).mono (by rw [Nat.succ_mul]; omega)

theorem table_count (h : Le K r) (ht : t ≤ r) (hd : d ≤ r) :
    Le (teamCost (2^d) K f t) (20*(r+1)*(f+1)) := by
  have n := h.mul ((Le.pow2 1).mul (Le.pow2 (f*t)))
  have m := n.mul (Le.pow2 d)
  have a := ((m.mul (Le.pow2 d)).mul (Le.self (1+1))).succ.succ
  have b := m.add (Le.self 3)
  exact ((a.sq 2).mul b).mono (by rcases max_choice (r + (1+f*t) + d) 3 with E|E <;> rw [E] <;> nlinarith [Nat.mul_le_mul_left f ht])

theorem lookup_count (h : Le K r) (ht : t ≤ r) (hd : d ≤ r) (hr : 5 ≤ r) (hf : 0 < f) :
    localCost (2^d) K f t d ≤ r^8*f := by
  have hw := work_count (table_count (f := f) h ht hd) d d
  have final := (Le.pow2 d).mul (gates_count hw d d).succ
  apply (Nat.clog_le_of_le_pow final).trans
  have f1 : f+1 ≤ 2*f := by omega
  have r1 : r+1 ≤ 2*r := by omega
  have s : 20*(r+1)*(f+1) ≤ 80*r*f := (Nat.mul_le_mul (Nat.mul_le_mul_left _ r1) f1).trans_eq (by ring)
  have rf : r ≤ r*f := Nat.le_mul_of_pos_right _ hf
  have a : 2*d+2*(20*(r+1)*(f+1))+12 ≤ 170*r*f := by nlinarith
  have z : 175 ≤ r^6 := le_trans (by decide : 175 ≤ 5^6) (Nat.pow_le_pow_left hr _)
  have rr : 5*(r*f) ≤ r^2*f := by nlinarith [Nat.mul_le_mul_right (r*f) hr]
  refine le_trans ?_ (show 175 * (r^2*f) ≤ r^8*f by
    exact (Nat.mul_le_mul_right _ z).trans_eq (by ring))
  nlinarith [Nat.mul_le_mul hd a,Nat.mul_le_mul hd (show d+1 ≤ 2*r*f by nlinarith)]
end CompactFE.Arrays
