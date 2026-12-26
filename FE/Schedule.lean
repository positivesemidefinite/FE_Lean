module
public import FE.Dimensions
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Plug both dimension choices into the final adaptive loss. The
obfuscator schedule and polynomial observer costs are external here. -/
noncomputable section
namespace CompactFE.Target
open Filter Shared Concrete Cryptography Programs
set_option maxHeartbeats 1600000
variable {u : ℕ} {ρ : ℝ} {a n d q r o s L m β : ℕ → ℕ} {adv : ℕ → ℝ}

theorem dim_poly (hd : PolyBounded d) (hp : ∀ i, 1 ≤ d i) :
    PolyBounded (fun i => dim u (d i)) :=
  (show PolyBounded (fun i => 4*(d i)^u) by fun_prop).mono
    (fun i => (dim_bounds (d i) (hp i)).2)

theorem sample_poly (hd : PolyBounded d) : PolyBounded (fun i => samples (d i)) := by
  unfold samples ell
  fun_prop

theorem seed_poly (hd : PolyBounded d) (h : ∀ i, ∃ j : ℕ, 1 ≤ j ∧ d i = 4^j) :
    PolyBounded (fun i => shortSeed (d i)) := by
  have hs := sample_poly hd
  apply (show PolyBounded (fun i => samples (d i)*ell (d i)) by unfold ell; fun_prop).mono
  intro i
  obtain ⟨j,hj,e⟩ := h i
  rw [e]
  have := fits j hj
  omega

theorem seed_superlog (hd : Superlog d) : Superlog (fun i => shortSeed (d i)) := by
  intro c
  filter_upwards [hd c] with i hi
  exact hi.trans (Nat.pow_le_pow_right (by decide)
    (show d i ≤ shortSeed (d i) by unfold shortSeed coins; omega))

theorem schedule (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ)
    (hn : PolyBounded n) (hq : PolyBounded q) (ho : PolyBounded o)
    (hs : PolyBounded s) (hrep : PolyBounded r)
    (hgood : Superlog fun i => 2^(m i)) (hpad : Gap L β)
    (bound : ∀ᶠ i in atTop,
      let t := shortDim u (i,n i)
      let d := longDim u false (i,n i)
      let η := 1/(2:ℝ)^2^(m i)
      let ε := 2^(L i)/(2:ℝ)^(β i) + η
      let γ := samplingLoss t + error ρ t
      let ζ := (r i:ℝ)*(samplingLoss d + error ρ d)
      |adv i| ≤ 2*loss (shortSeed t) (2*shortSeed t) (q i) η ε γ (missingLoss (2*shortSeed t) ζ) +
        2^(2*n i+1)*(n i*maskingLoss (q i) i ζ + q i*tableLoss (n i) (o i) (s i) ζ) +
        ((q i).choose 2:ℝ)/2^i) : Negligible adv := by
  let t := fun i => shortDim u (i,n i)
  let d := fun i => longDim u false (i,n i)
  have ht : PolyBounded t := dim_poly (u := u) (d := fun i => Nat.clog 2 (i+2))
    ((show PolyBounded (fun i => i+2) by fun_prop).mono (fun i =>
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_pow_self (by decide)).le))
    (fun _ => Nat.clog_pos (by decide) (by omega))
  have hd : PolyBounded d := dim_poly (u := u) (d := fun i => i+n i+2) (by fun_prop) (by intro i; change 1 ≤ i+n i+2; omega)
  have ha := seed_poly ht (fun i => ⟨_,le_max_left _ _,rfl⟩)
  have short (i : ℕ) : (Nat.clog 2 (i+2))^2 ≤ level ρ (t i) ∧ level ρ (t i) ≤ t i :=
    scale hr hr' hu _ (Nat.clog_pos (by decide) (by omega))
  have long (i : ℕ) : (i+n i+2)^2 ≤ level ρ (d i) ∧ level ρ (d i) ≤ d i :=
    scale hr hr' hu _ (by omega)
  have low (i : ℕ) := (long i).1.trans (long i).2
  have high : Superlog t := square_superlog fun i => (short i).1.trans (short i).2
  exact rates hn hq ha ho hs hrep
    (absorbs fun i => (low i).trans (Nat.le_self_pow (by decide) _))
    (absorbs fun i => (low i).trans (by omega)) (absorbs fun i => (long i).1)
    (sample_poly hd) (sample_poly ht) (seed_superlog high) high
    (square_superlog fun i => (short i).1) hgood hpad bound

end CompactFE.Target
