module
public import FE.Eventual
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A sequence of legal settings. The internal LWE dimension 4^(n^12)
beats each fixed power of 2^(n^11), for every fixed positive ρ. -/
noncomputable section
namespace CompactFE.Arrays
open ThreeXors ThreeXors.Paper Modular Filter Shared
open Dynamic.Construction (beats_poly)
set_option maxHeartbeats 4200000
variable {κ c₀ a m β n r : ℕ} {ρ : ℝ}

def base (n : ℕ) := 2^(n^11)
def index (n : ℕ) := 100*n^11

theorem late {P : ℕ → Prop} (hp : ∀ᶠ n in atTop, P n) : ∀ᶠ m : ℕ in atTop, P (2^m) := by
  obtain ⟨t,h⟩ := eventually_atTop.1 hp
  filter_upwards [eventually_ge_atTop t] with m hm using h _ (hm.trans Nat.lt_two_pow_self.le)

theorem grow {f : ℕ → ℕ} (h : PolyBounded f) : ∀ᶠ n : ℕ in atTop, f n ≤ base n := by
  filter_upwards [beats_poly h] with n hn using
    hn.trans (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) n))

theorem hardness (hr : 0 < ρ) (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, (base n)^a ≤ level ρ (4^(n^12)) := by
  obtain ⟨u,hu⟩ := exists_nat_gt (a/ρ)
  have he := (div_lt_iff₀ hr).mp hu
  filter_upwards [eventually_ge_atTop u] with n hn
  apply Nat.le_floor
  rw [Nat.cast_pow,← Real.rpow_natCast]
  have ge : 1 ≤ (base n : ℝ) := by exact_mod_cast Nat.two_pow_pos _
  apply (Real.rpow_le_rpow_of_exponent_le ge he.le).trans
  rw [Real.rpow_natCast_mul (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hr.le
  have cmp : (base n)^u ≤ 4^(n^12) := by
    unfold base
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      ((Nat.mul_le_mul_left (n^11) hn).trans_eq (pow_succ n 11).symm)).trans
        (Nat.pow_le_pow_left (by decide) _)
  exact_mod_cast cmp

theorem settings (κ c₀ : ℕ) : ∀ᶠ n : ℕ in atTop, ∃ s : Setting κ c₀,
    s.W = base n ∧ s.j = index n ∧
    Generic.segments κ * (Generic.segments κ + Generic.E κ * s.j + 2) ≤ 2^s.j := by
  filter_upwards [eventually_ge_atTop 100,
    grow (show PolyBounded fun n => c₀^2*(index n+2) by unfold index; fun_prop),
    grow (show PolyBounded fun n => Generic.segments κ *
      (Generic.segments κ + Generic.E κ * index n + 2) by unfold index; fun_prop)]
    with n hn h₁ h₂
  let r := base n
  have hr : 100 ≤ r := hn.trans ((Nat.le_self_pow (by decide : 11 ≠ 0) n).trans Nat.lt_two_pow_self.le)
  have eq : 2^index n = r^100 := by unfold r base index; rw [mul_comm, pow_mul]
  have ge : base n ≤ 2^index n := eq ▸ Nat.le_self_pow (by decide) _
  have small : 4*c₀^2*(r+12)^2 ≤ r^100 := by
    have hc : c₀^2 ≤ r := le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < index n+2)) h₁
    have comp := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hc) (Nat.pow_le_pow_left (by omega : r+12 ≤ 2*r) 2)
    exact comp.trans ((le_of_eq (by ring : 4*r*(2*r)^2 = 16*r^3)).trans (absorb hr (by decide) (by decide)))
  have large : 0 < r ∧ 0 < index n ∧ c₀^2*(index n+2) ≤ 2^index n ∧ 4*c₀^2*(r+12)^2 ≤ 2^index n :=
    ⟨by omega,by unfold index; positivity,h₁.trans ge,small.trans_eq eq.symm⟩
  exact ⟨⟨r,index n,large⟩,rfl,rfl,h₂.trans ge⟩

theorem security_level (hr : 100 ≤ r) (ha : a ≤ r) (hβ : β ≤ r^m)
    (hu : n ≤ r^m) : 32*(a*(β+n)) ≤ r^(m+2) := by
  have p := Nat.mul_le_mul_left 32 (Nat.mul_le_mul ha (show β+n ≤ 2*r^m by omega))
  refine p.trans ?_
  rw [pow_add]
  nlinarith [Nat.mul_le_mul_right (r^m*r) (show 64 ≤ r by omega)]
end CompactFE.Arrays
