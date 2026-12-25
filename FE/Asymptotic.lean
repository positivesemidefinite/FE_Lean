module
public import FE.Selective
public import FE.Generator
public import Shared.Cryptography.Asymptotics
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section


/-! Accounting for the exponential factor from adaptive challenges.
The loss for the short-input obfuscator stays outside that factor. -/
noncomputable section
namespace CompactFE
open Cryptography Complexity Shared Filter Programs
variable {n q a d m : ℕ → ℕ} {η ε γ δ α β adv : ℕ → ℝ}

def Superlog (a : ℕ → ℕ) := ∀ c : ℕ, ∀ᶠ i in atTop, i^c ≤ 2^(a i)

theorem inv_superlog (ha : Superlog a) : Negligible fun i => 1/(2:ℝ)^(a i) := by
  apply negligible_def.mpr
  intro c
  filter_upwards [ha c,eventually_gt_atTop 0] with i hi hp
  rw [abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hi)

theorem sampling_negligible (hd : Superlog d) (hp : PolyBounded fun i => samples (d i)) :
    Negligible fun i => samplingLoss (d i) := by
  have h₁ : Superlog (fun i => (d i)^2) := by
    intro c
    filter_upwards [hd c] with i hi
    exact hi.trans (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  have h₂ : Superlog (fun i => 2*d i) := by
    intro c
    filter_upwards [hd c] with i hi
    exact hi.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h := ((((inv_superlog h₁).poly_mul (m := fun _ => 4) (by fun_prop)).poly_mul hp).add (inv_superlog h₂))
  simpa only [samplingLoss, one_div_pow, Nat.cast_ofNat] using h

theorem long_loss (hm : PolyBounded m)
    (h : ∀ᶠ i in atTop, |α i| ≤ (m i : ℝ)/2^(2*n i+i)) :
    Negligible fun i => 2^(2*n i) * α i := by
  apply (Negligible.inv_two_pow.poly_mul hm).of_le
  filter_upwards [h] with i hi
  rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^(2*n i))]
  apply (mul_le_mul_of_nonneg_left hi (by positivity)).trans
  rw [pow_add]
  exact le_of_eq (by field_simp)

theorem simultaneous_negligible (hq : PolyBounded q) (he : Negligible η)
    (h : ∀ᶠ i in atTop, |adv i| ≤ (q i+1:ℝ)*η i) : Negligible adv := by
  apply (he.poly_mul (m := fun i => q i + 1) (by fun_prop)).of_le
  simpa using h

theorem negligible_bound (hn : PolyBounded n) (hq : PolyBounded q) (ha : Superlog a)
    (hη : Negligible η) (hε : Negligible ε) (hγ : Negligible γ) (hδ : Negligible δ)
    (hα : Negligible fun i => 2^(2*n i) * α i)
    (hβ : Negligible fun i => 2^(2*n i) * β i)
    (h : ∀ᶠ i in atTop, |adv i| ≤ 2*loss (a i) (2*a i) (q i) (η i) (ε i) (γ i) (δ i) +
      2^(2*n i+1)*((n i:ℝ)*α i + q i*β i) + ((q i).choose 2:ℝ)/2^i) : Negligible adv := by
  have short := ((hη.add hγ).add (inv_superlog ha)).add
    ((hε.add hδ).poly_mul (m := fun i => q i + 1) (by fun_prop))
  have long := (hα.poly_mul hn).add (hβ.poly_mul hq)
  have hc : PolyBounded (fun i => (q i).choose 2) :=
    (show PolyBounded (fun i => (q i)^2) by fun_prop).mono (fun _ => Nat.choose_le_pow _ _)
  apply (((short.add long).poly_mul (m := fun _ => 2) (by fun_prop)).add
    (Negligible.inv_two_pow.poly_mul hc)).of_le
  filter_upwards [h] with i hi
  refine hi.trans (le_of_eq ?_)
  have im : (2:ℝ)^a i / 2^(2*a i) = 1/2^(a i) := by
    rw [two_mul (a i),pow_add]
    field_simp
  simp only [loss,im,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

end CompactFE
