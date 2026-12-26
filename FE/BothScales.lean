module
public import FE.Parameters
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! No numerical conjecture about the general construction is required.
One setting handles the two internal scales and a whole interval of
input sizes and security exponents at once. -/
noncomputable section
namespace CompactFE.Arrays
open ThreeXors ThreeXors.Paper Modular Filter Shared
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 5500000
variable {κ c₀ a m β n r : ℕ} {ρ : ℝ}

def overhead (κ : ℕ) := 200*exponent κ+200

theorem upper_scale (s : Setting κ c₀) (win : 2^s.j = r^100) (hm : m ≤ r^200) :
    s.U^2*m ≤ r^overhead κ := by
  apply (Nat.mul_le_mul_left _ hm).trans
  unfold Setting.U overhead
  rw [win,← pow_mul,← pow_mul,← pow_add]
  exact le_of_eq (by congr 1; ring)

def edge (m : ℕ) := 2^(m*(2^m)^11)

theorem top (hr : 0 < ρ) (a : ℕ) :
    ∀ᶠ m : ℕ in atTop, 64*a*(2*edge m+2) ≤ level ρ (4^((2^m)^12)) := by
  obtain ⟨u,hu⟩ := exists_nat_gt (1/ρ)
  have he := (div_lt_iff₀ hr).mp hu
  filter_upwards [Dynamic.Construction.beats_poly (show PolyBounded fun m => (64*a+2+m)*u by fun_prop)] with m h
  have n : 1 ≤ (2^m)^11 := Nat.pow_pos (Nat.two_pow_pos _)
  have z : 1 ≤ edge m := Nat.two_pow_pos _
  let v := (64*a+2+m)*(2^m)^11
  have le : Le (64*a*(2*edge m+2)) v := by
    refine (((Le.self (64*a)).mul ((Le.pow2 2).mul (Le.pow2 (m*(2^m)^11)))).down ?_).mono ?_
    · exact Nat.mul_le_mul_left _ (by change 2*edge m+2 ≤ 4*edge m; omega)
    · unfold v; rw [add_mul (64*a+2)]
      have := Nat.le_mul_of_pos_right (64*a+2) n
      omega
  apply le_trans le
  apply Nat.le_floor
  have ge : 1 ≤ ((2^v : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos v
  apply (show ((2^v : ℕ) : ℝ) ≤ _ from by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ge he.le).trans
  rw [Real.rpow_natCast_mul (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hr.le
  have cmp : (2^v)^u ≤ 4^((2^m)^12) := by
    rw [← pow_mul]
    have vu : v*u ≤ (2^m)^12 := by
      unfold v; rw [mul_right_comm]
      exact (Nat.mul_le_mul_right _ h).trans_eq (pow_succ' (2^m) 11).symm
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) vu).trans (Nat.pow_le_pow_left (by decide) _)
  exact_mod_cast cmp

theorem at_both (hk : 0 < κ) (hr : 0 < ρ) (c₀ a c h i₀ : ℕ) :
    ∀ᶠ m : ℕ in atTop, let n := 2^m
    ∃ s : Setting κ c₀, s.W = base n ∧ s.j = index n ∧
      ∀ z β : ℕ, 1 ≤ z → z ≤ (base n)^200 → β ≤ 2*edge m+2 → Sizes ρ c h i₀ s a z β := by
  let D := overhead κ
  let C := D+4
  filter_upwards [late (settings κ c₀),geometry C,
    late (hardness hr (D+102)),top hr a,
    late (grow (show PolyBounded fun n => h*(n^12+1) by fun_prop)),
    late (grow (show PolyBounded fun n => (D+16)*n^12 by fun_prop)),
    late (eventually_ge_atTop (c+a+i₀+512))] with m setting geo B₁ B₂ hw big hn
  let n := 2^m
  let r := base n
  let x := 2^C * n^11
  let d := ell (4^(n^12))
  let p := samples (4^(n^12))-1
  have hn' : c+a+i₀+512 ≤ n := hn
  have nr : n ≤ r := (Nat.le_self_pow (by decide : 11 ≠ 0) n).trans Nat.lt_two_pow_self.le
  have ge : 100 ≤ r := by omega
  have ix : i₀ ≤ n^12 := (by omega : i₀ ≤ n).trans (Nat.le_self_pow (by decide) _)
  have xlo : i₀ ≤ x := ((by omega : i₀ ≤ n).trans (Nat.le_self_pow (by decide : 11 ≠ 0) _)).trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos C))
  have w : n^11*3+(1+n^11*D) ≤ x := by
    have hc : D+4 ≤ 2^C := Nat.lt_two_pow_self.le
    have hpos : 1 ≤ n^11 := Nat.pow_pos (by omega)
    unfold x
    apply le_trans _ (Nat.mul_le_mul_right (n^11) hc)
    rw [add_mul,mul_comm D]
    omega
  have helper : (D+16)*n^12 ≤ r := big
  have hd : d ≤ r := by unfold d; rw [ell_power]; exact (Nat.mul_le_mul_right _ (by omega : 16 ≤ D+16)).trans helper
  have small : n^11*D ≤ r := by
    rw [mul_comm]
    exact (Nat.mul_le_mul (by omega : D ≤ D+16) (Nat.pow_le_pow_right (by omega) (by decide))).trans helper
  have hp := pointers (by omega : 512 ≤ n)
  have hp' : Le p r := hp.mono (by
    unfold arity height
    rw [show n^3*(8*n^9) = 8*n^12 by ring]
    exact (Nat.mul_le_mul_right _ (by omega : 8 ≤ D+16)).trans helper)
  obtain ⟨s,hs,hj,seg⟩ := setting
  have win : 2^s.j = r^100 := by rw [hj]; unfold r base index; rw [mul_comm,pow_mul]
  refine ⟨s,hs,hj,fun z β zpos zu hu => ⟨n^12,ix,?_⟩⟩
  have upper : s.U^2*z ≤ r^D := upper_scale s win zu
  have ls : 32 * (a * (β + s.U^2*z)) ≤ level ρ (4^(n^12)) := by
    have e₁ := (Nat.mul_le_mul_left _ hu).trans B₂
    have e₂ : 64 * a * (s.U^2*z) ≤ level ρ (4^(n^12)) := by
      have ha : 64*a ≤ r^102 :=
        (Nat.mul_le_mul_left 64 (by omega : a ≤ r)).trans (by
          simpa using absorb ge (by decide : 64 ≤ 100) (by decide : 1 < 102))
      exact (Nat.mul_le_mul ha upper).trans (by rw [← pow_add,add_comm]; exact B₁)
    linarith only [e₁,e₂]
  intro z' hz
  have up : 1 ≤ s.U := Nat.pow_pos (Nat.two_pow_pos _)
  have z₁ : z ≤ z' ∧ z' ≤ s.U*z := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    have := Nat.le_mul_of_pos_left z up
    rcases hz with rfl|rfl <;> omega
  have N : s.U*z' ≤ r^D := (Nat.mul_le_mul_left _ z₁.2).trans (by rw [← mul_assoc,← pow_two]; exact upper)
  have room : Le (s.U*z') (n^11*D) := ((Le.pow2 (n^11)).sq D).down N
  have amount := (Nat.mul_le_mul_left (r^102) N).trans
    (show r^102*r^D ≤ level ρ (4^(n^12)) by rw [← pow_add,add_comm]; exact B₁)
  exact arithmetic s hk ge rfl win seg (zpos.trans z₁.1) (room.mono small) hd hp' (by omega)
    (hw.trans_eq hs.symm) hs.le amount (by rw [Nat.le_div_iff_mul_le (by decide),mul_comm]; exact ls)
    xlo (by unfold arity; positivity) hp geo.level geo.bound geo.log
    (geo.covers room w) geo.digest

end CompactFE.Arrays
