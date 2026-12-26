module
public import FE.ArrayRoom
public import ThreeXors.Paper.General.Translation.Basic
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Simultaneous room for the rows, trees and arrays. -/
namespace CompactFE.Arrays
open ThreeXors ThreeXors.Paper Modular
set_option maxHeartbeats 4200000
variable {κ c₀ z d p L c B h w r i₀ x j H T : ℕ}

theorem large_exponent (κ : ℕ) : 6 ≤ exponent κ := by
  rw [exponent_eq,Generic.E]
  generalize Generic.segments κ = m
  cases m <;> rw [Generic.exponent] <;> omega

theorem tree_room (s : Setting κ c₀) (hk : 0 < κ) (hr : 100 ≤ r) (er : r = 2^w)
    (win : 2^s.j = r^100) (segments : Generic.segments κ *
      (Generic.segments κ + Generic.E κ * s.j + 2) ≤ 2^s.j)
    (hz : 1 ≤ z) (hp : 0 < T) (ht : T ≤ r) (log : 256*((T+T).log2+2)^3 ≤ w) :
    Generic.Room κ s.j z (s.U*z) (T+T) (r^40) (r^40*z) := by
  refine ⟨hk,segments,hz,by rw [s.U_eq],by omega,?_,?_⟩
  · rw [win]
    have a : 2^(256*((T+T).log2+2)^3) ≤ r := (Nat.pow_le_pow_right (by decide : 0 < 2) log).trans_eq er.symm
    have b : r^40+1 ≤ 2*r^40 := by have := Nat.pow_pos (by omega : 0 < r) (n := 40); omega
    refine (Nat.mul_le_mul a b).trans ?_
    rw [mul_left_comm,← pow_succ']
    exact absorb hr (by decide) (by decide)
  · rw [win]
    have a : 256*(T+T+1)^3 ≤ r^40 := by
      have low : 256*3^3 ≤ r^2 := by nlinarith
      have e := Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (by omega : T+T+1 ≤ 3*r) 3)
      rw [mul_pow,← mul_assoc] at e
      refine e.trans ((Nat.mul_le_mul_right _ low).trans ?_)
      rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)
    have b := a.trans (Nat.le_mul_of_pos_right _ hz)
    have := absorb' (x := z) hr (by decide : 2 ≤ 100) (by decide : 40 < 100)
    omega

theorem arithmetic (s : Setting κ c₀) (hk : 0 < κ) (hr : 100 ≤ r) (er : r = 2^w)
    (win : 2^s.j = r^100) (segments : Generic.segments κ *
      (Generic.segments κ + Generic.E κ * s.j + 2) ≤ 2^s.j)
    (hz : 1 ≤ z) (hn : Le (s.U*z) r) (hd : d ≤ r) (hp : Le p r)
    (hc : c ≤ r) (hw : h ≤ s.W) (hw' : s.W ≤ r) (hb : r^102*(s.U*z) ≤ B)
    (hl : L ≤ B/32) (hx : i₀ ≤ x) (hj : 0 < j) (hp' : p ≤ 2^(j*H))
    (hd' : d ≤ 2^x.log2^5)
    (ht : teams x j H d ≤ r)
    (log : 256*((teams x j H d + teams x j H d).log2+2)^3 ≤ w)
    (room : width x j H (2*(s.U*z)) ≤ 2^x)
    (dig : digestSize x j H d 1 ≤ r^5) :
    Arithmetic s d p z L c B h i₀ := by
  let N := s.U*z
  have large : 8*(2^s.j*(2^s.j*z)) ≤ N := by
    change _ ≤ (2^s.j)^exponent κ*z
    rw [← mul_assoc (2^s.j) (2^s.j),← pow_two,← mul_assoc]
    apply Nat.mul_le_mul_right
    apply le_trans _ (Nat.pow_le_pow_right (Nat.two_pow_pos _) (large_exponent κ))
    rw [win,← pow_mul,← pow_mul]
    exact absorb hr (by decide) (by decide)
  have up : z ≤ N := Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.two_pow_pos _))
  have n : 1 ≤ N := hz.trans up
  have b : 32*(2^s.j*z) ≤ B := by
    rw [win]
    exact ((absorb' hr (by decide : 32 ≤ 100) (by decide : 100 < 102)).trans (Nat.mul_le_mul_left _ up)).trans hb
  have b' : 100*(r*N) ≤ B := by
    have := (absorb' (x := N) hr (by decide : 100 ≤ 100) (by decide : 1 < 102)).trans hb
    simpa using this
  have base : N ≤ r*N := Nat.le_mul_of_pos_left _ (by omega)
  have rn := hr.trans (Nat.le_mul_of_pos_right r n)
  have hint : (s.W+1)*z ≤ 2*(r*N) :=
    (Nat.mul_le_mul (by omega : s.W+1 ≤ 2*r) up).trans_eq (mul_assoc ..)
  refine ⟨⟨large,x,hx,j,H,r^40,r^40*z,tree_room s hk hr er win segments hz (by unfold teams blocks; positivity) ht log,
    fun f lo hi => ?_⟩,by omega,by change 4*N+3 ≤ _; omega,hw,by omega⟩
  have mon : width x j H f ≤ 2^x := le_trans (by unfold width; gcongr) room
  have hm : digestSize x j H d f ≤ r^5*f := by
    apply le_trans _ (Nat.mul_le_mul_right f dig)
    exact le_of_eq (by unfold digestSize width; ring)
  have sub : blocks x j H ≤ teams x j H d := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨⟨by omega,hj,hd',hp',mon⟩,_,_,_,_,array_room hr hp hn hd hz lo hi ht (sub.trans ht)
    hm hc (hw.trans hw') ?_ ?_⟩
  · exact (Nat.mul_le_mul_right N (Nat.pow_le_pow_right (by omega) (by decide : 50 ≤ 102))).trans hb
  · omega

end CompactFE.Arrays
