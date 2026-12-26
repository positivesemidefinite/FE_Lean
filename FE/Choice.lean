module
public import FE.BothScales
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The least integer m for which T ≤ edge m gives one sequence of
settings, independent of all polynomial bounds on the small circuits. -/
noncomputable section
namespace CompactFE.Arrays
open ThreeXors ThreeXors.Paper Modular Filter Shared
set_option maxHeartbeats 4200000
variable {κ c₀ a m β n r : ℕ} {ρ : ℝ}

theorem edge_large (T : ℕ) : ∃ m, T ≤ edge m :=
  ⟨T, (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.two_pow_pos T) (n := 11))).trans Nat.lt_two_pow_self.le⟩
def pick (T : ℕ) := Nat.find (edge_large T)
def unit (T : ℕ) := 2^pick T
def size (T : ℕ) := base (unit T)

theorem fits (T : ℕ) : T ≤ edge (pick T) := Nat.find_spec (edge_large T)
theorem prior {T m : ℕ} (hm : m < pick T) : edge m < T := lt_of_not_ge (Nat.find_min (edge_large T) hm)

theorem tendsto_pick : Tendsto pick atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_gt_atTop (edge m)] with T ht
  by_contra! h
  have contra : edge (pick T) ≤ edge m := by unfold edge; gcongr <;> decide
  exact ht.not_ge ((fits _).trans contra)

theorem tendsto_unit : Tendsto unit atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [tendsto_pick.eventually (eventually_ge_atTop m)] with T ht using
    le_trans ht (show pick T ≤ 2^pick T from Nat.lt_two_pow_self.le)

theorem tendsto_size : Tendsto size atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [tendsto_unit.eventually (eventually_ge_atTop m)] with T ht using
    (le_trans ht (Nat.le_self_pow (by decide : 11 ≠ 0) _)).trans Nat.lt_two_pow_self.le

theorem subpower (k : ℕ) : ∀ᶠ T : ℕ in atTop, size T ^ k ≤ T := by
  filter_upwards [tendsto_pick.eventually (eventually_gt_atTop (2^11*k))] with T ht
  change 2^11*k < pick T at ht
  obtain ⟨m,e⟩ : ∃ m, pick T = m+1 := ⟨pick T-1,by omega⟩
  apply le_trans _ (prior (show m < pick T by omega)).le
  unfold size base unit edge
  rw [e,← pow_mul 2 _ k,pow_succ 2 m,mul_pow]
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_assoc,mul_comm m]
  exact Nat.mul_le_mul_left _ (by omega)

theorem small_poly (k : ℕ) : ∀ᶠ T : ℕ in atTop, T^k ≤ 2^size T := by
  filter_upwards [tendsto_unit.eventually
    (grow (show PolyBounded fun n => n*n^11*k by fun_prop))] with T ht
  apply ((Le.down (Le.pow2 _) (fits T)).sq k).mono
  have he : pick T ≤ unit T := Nat.lt_two_pow_self.le
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)).trans ht

theorem reserve (k : ℕ) : ∀ᶠ T : ℕ in atTop, 2*T+2 ≤ 2^size T ∧ T^k ≤ 2^size T := by
  filter_upwards [small_poly k,small_poly 2,eventually_ge_atTop 4] with T h h' ht
  exact ⟨(by nlinarith : 2*T+2 ≤ T^2).trans h',h⟩

theorem setting (hk : 0 < κ) (hr : 0 < ρ) (c₀ a c h i₀ : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∃ s : Setting κ c₀,
      s.W = size T ∧ s.j = index (unit T) ∧ Sizes ρ c h i₀ s a (size T) (2*T+2) := by
  filter_upwards [tendsto_pick.eventually (at_both hk hr c₀ a c h i₀)] with T ht
  obtain ⟨s,e,f,ok⟩ := ht
  exact ⟨s,e,f,ok _ _ (Nat.two_pow_pos _) (Nat.le_self_pow (by decide) _) (by have := fits T; omega)⟩

theorem output (a₀ k : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ p : ObfuscatorParameters κ c₀,
      p.j = index (unit T) → p.m = size T → (a₀ * (p.U^2 * p.m))^k ≤ T := by
  filter_upwards [subpower ((1+overhead κ)*k),tendsto_size.eventually (eventually_ge_atTop a₀)]
    with T bound big
  intro p hj hm
  have win : 2^p.j = size T^100 := by rw [hj]; unfold size base index; rw [mul_comm,pow_mul]
  have e := upper_scale p.toSetting win (show p.m ≤ size T^200 by rw [hm]; exact Nat.le_self_pow (by decide) _)
  rw [pow_mul,pow_add,pow_one] at bound
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul big e) k).trans bound

end CompactFE.Arrays
