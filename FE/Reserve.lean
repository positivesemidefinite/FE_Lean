module
public import FE.Wires
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The two LWE scales have enough separation for all costs of expanding
and puncturing the long PRG, for any fixed polynomial observer. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Concrete Complexity Cryptography Filter Shared
set_option maxHeartbeats 2400000
variable {u : ℕ} {sel : Bool} {ρ : ℝ}

theorem beats_poly {f : ℕ → ℕ} (h : PolyBounded f) : ∀ᶠ i in atTop, f i ≤ 2^i := by
  filter_upwards [negligible_def.mp (Negligible.inv_two_pow.poly_mul h) 0] with i hi
  rw [pow_zero,div_one,abs_of_nonneg (by positivity),← mul_div_assoc,mul_one,
    div_le_iff₀ (by positivity),one_mul] at hi
  exact_mod_cast hi

theorem short_small (u : ℕ) : ∀ᶠ i : ℕ in atTop, shortDim u (i,0) ≤ i := by
  obtain ⟨M,h⟩ := eventually_atTop.1
    (beats_poly (show PolyBounded (fun j => 4*(j+1)^u + 1) by fun_prop))
  filter_upwards [eventually_ge_atTop (2^M)] with i hi
  have hc : M < Nat.clog 2 (i+2) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)
  let j := Nat.clog 2 (i+2)-1
  have e : j + 1 = Nat.clog 2 (i+2) := by unfold j; omega
  have p := h j (by omega)
  rw [e] at p
  have s : 2^j < i+2 := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega)
  have := (dim_bounds (u := u) (Nat.clog 2 (i+2)) (by omega)).2
  change dim u (Nat.clog 2 (i+2)) ≤ i
  omega

def work (a i Q r : ℕ) :=
  1*(r*r) + (1*(2*a)+1)*((2*a)*(r*r)) + Q*(r*r) + Q*(i*(r*r)) + 2 + r*r

theorem overhead (u c d : ℕ) : ∀ᶠ i : ℕ in atTop,
    work (a u (i,0)) i ((i+2)^c) ((i+2)^d) ≤ 2^i := by
  have ht : PolyBounded (fun i => shortDim u (i,0)) := PolyBounded.id.of_eventually_le (short_small u)
  have ha : PolyBounded (fun i => a u (i,0)) :=
    seed_poly ht (fun i => ⟨_,le_max_left _ _,rfl⟩)
  apply beats_poly
  unfold work
  fun_prop

theorem budget (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) (c d : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ n : ℕ,
    let Q := (i+2)^c
    let r := (i+2)^d
    let t := shortDim u (i,n)
    let m := longDim u sel (i,n)
    Widths n Q (longSeed m) r →
    ∃ B, Budget n i t m Q (hardness ρ t) Q B r r (hardness ρ m) := by
  filter_upwards [short_small u,overhead u c d] with i hi h
  intro n Q r t m widths
  have hs : hardness ρ t ≤ 2^i := Nat.pow_le_pow_right (by decide)
    ((Target.scale hr hr' hu (Nat.clog 2 (i+2)) (Nat.clog_pos (by decide) (by omega))).2.trans hi)
  have hl : 2^i * 8 ≤ hardness ρ m := by
    rw [show (8:ℕ) = 2^3 by decide, ←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    let s := if sel then i+2 else i+n+2
    exact (show i+3 ≤ s^2 by unfold s; split <;> nlinarith [Nat.zero_le n]).trans
      (Target.scale hr hr' hu s (by unfold s; split <;> omega)).1
  change work (shortSeed t) i Q r ≤ 2^i at h
  unfold work at h
  refine ⟨5*hardness ρ t + 1*(r*r) + (1*(2*shortSeed t)+1)*((2*shortSeed t)*(r*r)) +
    Q*(r*r) + Q*(i*(r*r)) + 2,?_,?_,?_,?_,widths.grow,widths.bundle,widths.final,
    widths.tape,widths.pad⟩ <;> omega

theorem budgets (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) (c a : ℕ) :
    ∃ d : ℕ, a ≤ d ∧ ∀ᶠ i : ℕ in atTop, ∀ n ≤ (i+2)^c,
      let Q := (i+2)^c
      let r := (i+2)^d
      let t := shortDim u (i,n)
      let m := longDim u sel (i,n)
      ∃ B, Budget n i t m Q (hardness ρ t) Q B r r (hardness ρ m) := by
  obtain ⟨d,hd,h⟩ := streams u c a sel
  refine ⟨d,hd,?_⟩
  filter_upwards [h,budget (sel := sel) hr hr' hu c d] with i hi hb
  exact fun n hn => hb n (hi n hn)
end CompactFE.Dynamic.Construction
