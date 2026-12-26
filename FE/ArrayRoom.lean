module
public import FE.Counting
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A common choice of the many-key resources for all block lengths. -/
namespace CompactFE.Arrays
open Modular
set_option maxHeartbeats 4200000
variable {r K N f t T μ d z c B h L : ℕ}

theorem absorb {a i j : ℕ} (hr : 100 ≤ r) (ha : a ≤ 100) (h : i < j) : a*r^i ≤ r^j := by
  apply le_trans (Nat.mul_le_mul_right _ (ha.trans hr))
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) h

theorem absorb' {a i j x : ℕ} (hr : 100 ≤ r) (ha : a ≤ 100) (h : i < j) :
    a*(r^i*x) ≤ r^j*x := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (absorb hr ha h)

theorem cylinder_count (hr : 100 ≤ r) (ht : t ≤ r) (hd : d ≤ r) (hz : 1 ≤ z) :
    Le (2^d * terms (2^d) t d) (r^10*z) := by
  apply ((Le.pow2 d).mul (terms_count d t d)).mono
  refine le_trans ?_ ((absorb hr (by decide : 5 ≤ 100) (by decide : 2 < 10)).trans
    (Nat.le_mul_of_pos_right _ hz))
  nlinarith [Nat.mul_le_mul hd (Nat.add_le_add ht ht),Nat.mul_le_mul (Nat.add_le_add_right hd 1) hd]

theorem mono_count (hr : 100 ≤ r) (hp : Le K r) (hc : c ≤ r) (hT : T ≤ r) (hz : 1 ≤ z) :
    Le (((2^r)^c*(K+1)+1)^(T+2)) (r^10*z) := by
  apply ((((Le.pow2 r).sq c).mul hp.succ).succ.sq (T+2)).mono
  refine le_trans ?_ ((absorb hr (by decide : 6 ≤ 100) (by decide : 3 < 10)).trans
    (Nat.le_mul_of_pos_right _ hz))
  have a : r*c + (r+1) + 1 ≤ 3*r^2 := by nlinarith
  exact (Nat.mul_le_mul a (by omega : T+2 ≤ 2*r)).trans_eq (by ring)

theorem product_count (hr : 100 ≤ r) (hn : Le N r) (hT : T ≤ r) (hz : 1 ≤ z)
    (hf : f ≤ 2*N) (hm : μ ≤ r^5*f) :
    Le ((T+2+μ+1)^T) (r^10*z) := by
  have a := (Le.self T).add (Le.self 2)
  have b := ((Le.self r).sq 5).mul (((Le.pow2 1).mul hn).down hf)
  apply (((a.add (b.down hm)).succ).sq T).mono
  refine le_trans ?_ ((absorb hr (by decide : 10 ≤ 100) (by decide : 2 < 10)).trans
    (Nat.le_mul_of_pos_right _ hz))
  exact (Nat.mul_le_mul (by omega : max (max T 2 + 1) (r*5+(1+r))+1+1 ≤ 10*r) hT).trans_eq (by ring)

theorem array_room (hr : 100 ≤ r) (hk : Le K r) (hn : Le N r) (hd : d ≤ r)
    (hz : 1 ≤ z) (hf : z ≤ f) (hf' : f ≤ 2*N) (hT : T ≤ r) (ht : t ≤ r)
    (hm : μ ≤ r^5*f) (hc : c ≤ r) (hw : h ≤ r) (hb : r^50*N ≤ B) (hl : L ≤ B/16) :
    Bounds K N f T μ (2^d * terms (2^d) t d) (localCost (2^d) K f t d) L c r
      (2^(r^10*z)) (2^(r^20*f)) (r^30*N) B h (r^40) (r^40*z) := by
  have n : 1 ≤ N := by omega
  have rm : r ≤ r^10*z := (Nat.le_self_pow (by decide : 10 ≠ 0) r).trans (Nat.le_mul_of_pos_right _ hz)
  have rn : r ≤ r^30*N := (Nat.le_self_pow (by decide : 30 ≠ 0) r).trans (Nat.le_mul_of_pos_right _ n)
  have room : 1000*(r^30*N) ≤ B := by
    refine le_trans ?_ hb
    have big : 1000 ≤ r^2 := by nlinarith
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    refine (Nat.mul_le_mul_right _ big).trans ?_
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have toN {j : ℕ} (hj : j < 30) : r^j*f ≤ r^30*N := by
    refine (Nat.mul_le_mul_left _ hf').trans ?_
    rw [mul_left_comm]; exact absorb' hr (by decide) hj
  have cost := (lookup_count hk ht hd (by omega) (by omega : 0 < f)).trans (toN (by decide))
  refine ⟨by omega,hk,hw,by omega,by omega,by omega,?_,?_,hk.mono rm,
    cylinder_count hr ht hd hz,mono_count hr hk hc hT hz,product_count hr hn hT hz hf' hm,
    ?_,?_,?_,?_,?_,?_⟩
  · exact Nat.le_self_pow (by omega) _
  · exact ((Le.pow2 r).sq c).mono ((Nat.mul_le_mul_left _ hc).trans
      ((by rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 10) :
        r*r ≤ r^10).trans (Nat.le_mul_of_pos_right _ hz)))
  · apply ((Le.pow2 _).sq _).mono
    rw [mul_comm _ 4]
    exact (absorb' hr (by decide : 4 ≤ 100) (by decide : 10 < 20)).trans (Nat.mul_le_mul_left _ hf)
  · apply Nat.pow_le_pow_right (by decide)
    have a : r ≤ r^5*f := (Nat.le_self_pow (by decide : 5 ≠ 0) r).trans (Nat.le_mul_of_pos_right _ (by omega))
    have := absorb' (x := f) hr (by decide : 3 ≤ 100) (by decide : 5 < 20)
    omega
  · exact Nat.pow_le_pow_right (by decide) (toN (by decide))
  · have a : f*T ≤ 2*(r*N) := (Nat.mul_le_mul hf' hT).trans_eq (by ring)
    have b : N ≤ r*N := Nat.le_mul_of_pos_left _ (by omega)
    have d := absorb' (x := N) hr (by decide : 4 ≤ 100) (by decide : 1 < 30)
    rw [pow_one] at d
    omega
  · apply ((Le.pow2 _).sq _).mono
    rw [mul_comm _ 8]
    exact absorb' hr (by decide) (by decide)
  · apply (((Le.pow2 _).sq _).sq _).mono
    rw [mul_assoc,mul_comm _ (4*5)]
    exact absorb' hr (by decide) (by decide)
end CompactFE.Arrays
