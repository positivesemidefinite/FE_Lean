module
public import FE.Reduction
public import FE.Asymptotic
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The quantitative loss at the two generator scales. Only the long
scale pays for the 2^(2n) ordered challenge pairs. -/
noncomputable section
namespace CompactFE.Concrete
open Complexity Cryptography Filter Shared Programs
set_option maxHeartbeats 1500000
variable {n q a t d m r o s L β : ℕ → ℕ} {ρ : ℝ} {adv : ℕ → ℝ}

def Gap (x y : ℕ → ℕ) := (∀ᶠ i in atTop, x i ≤ y i) ∧ Superlog (fun i => y i - x i)

theorem gap_negligible (h : Gap L β) :
    Negligible fun i => (2:ℝ)^(L i) / 2^(β i) := by
  apply (inv_superlog h.2).of_le
  filter_upwards [h.1] with i hi
  rw [abs_of_pos (by positivity),pow_sub₀ _ (by norm_num) hi]
  exact le_of_eq (by field_simp)

theorem scaled_error (h₁ : Gap (fun i => 2*n i) (fun i => (d i)^2))
    (h₂ : Gap (fun i => 2*n i) (fun i => 2*d i))
    (h₃ : Gap (fun i => 2*n i) (fun i => level ρ (d i)))
    (hs : PolyBounded fun i => samples (d i)) (hr : PolyBounded r) :
    Negligible fun i => 2^(2*n i) * (r i * (samplingLoss (d i) + error ρ (d i))) := by
  have first := ((gap_negligible h₁).poly_mul (m := fun _ => 4) (by fun_prop)).poly_mul hs
  have h := ((first.add (gap_negligible h₂)).add (gap_negligible h₃)).poly_mul hr
  convert h using 1
  funext i
  simp only [samplingLoss,error,one_div_pow,Nat.cast_ofNat]
  ring

theorem unscale {δ : ℕ → ℝ} (h : Negligible fun i => (2:ℝ)^(2*n i) * δ i)
    (pos : ∀ i, 0 ≤ δ i) : Negligible δ := by
  apply h.of_le
  filter_upwards with i
  rw [abs_of_nonneg (pos i)]
  exact le_mul_of_one_le_left (pos i) (one_le_pow₀ (by norm_num))

theorem rates (hn : PolyBounded n) (hq : PolyBounded q) (ha : PolyBounded a)
    (ho : PolyBounded o) (hs : PolyBounded s) (hr : PolyBounded r)
    (h₁ : Gap (fun i => 2*n i) (fun i => (d i)^2))
    (h₂ : Gap (fun i => 2*n i) (fun i => 2*d i))
    (h₃ : Gap (fun i => 2*n i) (fun i => level ρ (d i)))
    (hd : PolyBounded fun i => samples (d i)) (ht : PolyBounded fun i => samples (t i))
    (htag : Superlog a) (hshort : Superlog t) (hlevel : Superlog fun i => level ρ (t i))
    (hgood : Superlog fun i => 2^(m i)) (hpad : Gap L β)
    (bound : ∀ᶠ i in atTop,
      let η := 1/(2:ℝ)^2^(m i)
      let ε := 2^(L i)/(2:ℝ)^(β i) + η
      let γ := samplingLoss (t i) + error ρ (t i)
      let ζ := (r i:ℝ)*(samplingLoss (d i) + error ρ (d i))
      |adv i| ≤ 2*loss (a i) (2*a i) (q i) η ε γ (missingLoss (2*a i) ζ) +
        2^(2*n i+1)*(n i*maskingLoss (q i) i ζ + q i*tableLoss (n i) (o i) (s i) ζ) +
        ((q i).choose 2:ℝ)/2^i) : Negligible adv := by
  let ζ := fun i => (r i:ℝ)*(samplingLoss (d i) + error ρ (d i))
  have hz : Negligible (fun i => 2^(2*n i) * ζ i) := scaled_error h₁ h₂ h₃ hd hr
  have base : Negligible ζ := unscale hz (by intro i; unfold ζ samplingLoss error; positivity)
  have miss := base.poly_mul (m := fun i => 2*(1*(2*a i)+1)*(2*a i)+1) (by fun_prop)
  have mask : Negligible (fun i => 2^(2*n i) * maskingLoss (q i) i (ζ i)) := by
    convert hz.poly_mul (m := fun i => q i*i+q i) (by fun_prop) using 1
    funext i
    simp only [maskingLoss,Nat.cast_add,Nat.cast_mul]
    ring
  have tables : Negligible (fun i => 2^(2*n i) * tableLoss (n i) (o i) (s i) (ζ i)) := by
    convert hz.poly_mul (m := fun i => n i + (n i + (s i+n i + o i))) (by fun_prop) using 1
    funext i
    simp only [tableLoss,GC.Nodes,Fintype.card_sum,Fintype.card_fin,Nat.cast_add]
    ring
  exact negligible_bound hn hq htag (inv_superlog hgood)
    ((gap_negligible hpad).add (inv_superlog hgood))
    ((sampling_negligible hshort ht).add (inv_superlog hlevel)) miss mask tables bound

end CompactFE.Concrete
