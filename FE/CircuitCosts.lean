module
public import FE.ItemBudget
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Plugging the small-circuit theorem into the full adaptive and
selective bounds. Time, representation and circuit compilation for
the chosen FE implementation are still necessary. -/
noncomputable section
namespace CompactFE.Dynamic
open ThreeXors.Paper Target Complexity Cryptography Filter Shared
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 4200000
variable {κ c₀ a₀ z p u : ℕ} {sel : Bool} {ρ : ℝ}
variable {I Y : Type} {run : I → Str p → Y}

def Method.Cost (M : Method κ c₀ run) (O : Obf κ c₀ a₀) (u b : ℕ) :=
  match M with
  | .direct J => Selected J.p (6*b)
  | .expanded E => E.Budget O u b

namespace Construction
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)

def LocalCosts :=
  ∀ c : ℕ, ∀ᶠ l : ℕ in atTop, ∀ n ≤ (l+2)^c,
    let i := (l,n)
    (D.sender i).Cost O u (b u i) ∧
    ∀ f, querySize f ≤ (l+2)^c → (D.reader i f).Cost O u (b u i)

theorem sizes (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) (t : ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ n : ℕ, let w := b u (l,n)
    40 ≤ w ∧ 20*w ≤ 2^Arrays.size (20*w) ∧ samples (dim u w) ≤ 2^w ∧ 4^t ≤ w := by
  have large : Tendsto (fun l => b u (l,0)) atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [tag_large hr hr' hu 1,eventually_ge_atTop (2^M)] with l h e
    rw [pow_one] at h
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (e.trans h)
    unfold b; omega
  have hp := sample_poly (dim_poly (u := u) (d := fun i => i+1) (by fun_prop) (fun i => Nat.succ_pos i))
  obtain ⟨a,ha⟩ := eventually_atTop.1 (beats_poly hp)
  obtain ⟨d,hd⟩ := eventually_atTop.1 (Arrays.reserve 1)
  filter_upwards [large.eventually (eventually_ge_atTop (40+4^t+a+d+1))] with l hl
  intro n
  let w := b u (l,n)
  change 40+4^t+a+d+1 ≤ w at hl
  have hc := Nat.zero_le (4^t)
  have h₀ : a ≤ w-1 := by omega
  have le := ha (w-1) h₀
  beta_reduce at le
  rw [Nat.sub_add_cancel (by omega : 1 ≤ w)] at le
  have big := (hd (20*w) (by omega)).1
  change 40 ≤ w ∧ 20*w ≤ 2^Arrays.size (20*w) ∧ samples (dim u w) ≤ 2^w ∧ 4^t ≤ w
  exact ⟨by omega,by omega,le.trans (Nat.pow_le_pow_right (by decide) (by omega)),by omega⟩

theorem schedule_of_costs (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ)
    (costs : D.LocalCosts O) : D.Schedule O ρ := by
  intro t c
  filter_upwards [costs c,sizes hr hr' hu t] with l hl hs
  intro n hn
  let i := (l,n)
  obtain ⟨hb,hm,hw,ht⟩ := hs n
  have lift {p : ℕ} {I Y : Type} {run : I → Str p → Y} (M : Method κ c₀ run)
      (cost : M.Cost O u (b u i)) :
      M.Schedule O (scale u i) (b u i) (power u i) ρ t := by
    cases M with
    | direct => exact cost
    | expanded E => exact (E.sufficient hr hr' hu cost hb hm hw ht).2
  obtain ⟨pub,keys⟩ := hl n hn
  exact ⟨lift _ pub,fun f hf => lift _ (keys f hf)⟩

theorem circuit_reduction (hr : 0 < ρ) (hr' : ρ < 1) (lwe : Assumption21 ρ) :
    ∃ u : ℕ, 1/ρ < ((u:ℚ):ℝ) ∧ ∃ κ > 0, ∃ c₀ a₀ z, ∃ O : Obf κ c₀ a₀,
      ObfuscationWorks κ c₀ a₀ z O ∧
      ∀ sel : Bool, ∀ D : Construction κ c₀ u sel,
        D.Implementation O ρ → D.LocalCosts O → Satisfies (D.family O) := by
  obtain ⟨κ,hκ,c₀,a₀,z,O,hO⟩ := provider
  obtain ⟨u,h⟩ := exists_nat_gt (2/ρ)
  have hu := (div_lt_iff₀ hr).mp h
  refine ⟨u,?_,κ,hκ,c₀,a₀,z,O,hO,fun sel D impl costs =>
    D.assemble O hr hr' hu lwe hO impl
      (D.remove_scales hκ hr hr' hu lwe (D.schedule_of_costs O hr hr' hu costs))⟩
  rw [Rat.cast_natCast,div_lt_iff₀ hr]
  linarith

end Construction
end CompactFE.Dynamic
