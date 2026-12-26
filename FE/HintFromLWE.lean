module
public import FE.HintSecurity
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The two uses of the hint condition in Section 3.3 require only
the numerical bounds on the number of hidden bits and test size. -/
noncomputable section
namespace CompactFE.Hint
open Cryptography Complexity ThreeXors.Paper Binary Filter
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {ρ : ℝ} {d p n B S : ℕ} [NeZero n]

theorem from_list (i : ℕ) (hi : 1 ≤ i) (hp : 0 < p) (fit : p < n)
    (len : slots (modulus (4^i)) p ≤ n)
    {f : Str (coins (4^i)) → Vec (modulus (4^i)) (p+1)}
    (hf : bounded (4^i) f) (security : ForLists (4^i) p B f)
    (rows : n*n ≤ 2^(B/16)) (pos : 0 < S) (size : S ≤ 2^(B/4)) : HintIsHardAt n S := by
  let e : Fin p ↪ Fin n := ⟨fun j => ⟨j.val+1,by omega⟩,fun i j h => by
    apply Fin.ext; exact Nat.succ.inj (congrArg Fin.val h)⟩
  have skip (t) : e t ≠ 0 := by simp [e,Fin.ext_iff]
  have sec := security (Pos n) (by simpa [Pos] using rows)
  refine hard e i hi hp len skip hf (sec.mono (Nat.add_le_add_right size _) le_rfl) ?_
  have h : (0:ℝ) < 1 / 2^(B/4) := by positivity
  exact lt_of_lt_of_le (by linarith : 1/(2:ℝ)^(B/4)/2 < 1/2^(B/4))
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast size))

def width (d : ℕ) := samples d + slots (d^8) (samples d-1)
theorem width_poly : Shared.PolyBounded width := by
  unfold width slots gate samples ell
  fun_prop

theorem hint_from_lwe (hr : 0 < ρ) (hr' : ρ < 1) (lwe : Assumption21 ρ) :
    ∀ᶠ i : ℕ in atTop,
      let d := 4^i
      let B := level ρ d
      ∀ n : ℕ, ∀ [NeZero n], width d ≤ n → n*n ≤ 2^(B/16) →
        ∀ S : ℕ, 0 < S → S ≤ 2^(B/4) → HintIsHardAt n S := by
  filter_upwards [list_from_lwe hr hr' lwe,eventually_ge_atTop 1] with i hi hi'
  intro d B n _ w rows S pos size
  obtain ⟨hp,f,hf,hs⟩ := hi
  unfold width at w
  refine from_list i hi' hp ?_ ?_ hf hs rows pos size
  · unfold d at w; omega
  · rw [Interval.power_mod]; unfold d at w; omega

theorem hint_at_powers (hr : 0 < ρ) (hr' : ρ < 1) (lwe : Assumption21 ρ) :
    ∃ c : ℕ, ∀ᶠ i : ℕ in atTop, ∀ h β : ℕ,
      c*(i+1) ≤ h → 2*h ≤ level ρ (4^i)/16 → β ≤ level ρ (4^i)/4 →
        HintIsHardAt (2^h) (2^β) := by
  obtain ⟨a,ha⟩ := Shared.polyBounded_iff_le_pow.mp width_poly
  refine ⟨2*a,?_⟩
  filter_upwards [hint_from_lwe hr hr' lwe,eventually_ge_atTop 1] with i hi hi'
  intro h β hlo hhi hb
  apply hi (2^h) _ _ _ (by positivity) (Nat.pow_le_pow_right (by decide) hb)
  · apply (ha _).trans
    have e : 4^i + 2 ≤ 2^(2*(i+1)) := by
      rw [pow_mul,pow_succ]; norm_num
      have : 0 < 4^i := by positivity
      omega
    apply (Nat.pow_le_pow_left e _).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  · rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
end CompactFE.Hint
