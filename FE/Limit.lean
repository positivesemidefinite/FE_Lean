module
public import FE.Construction
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Security as a uniform bound over all message lengths in a polynomial
range. In the selective case the long dimension depends on λ alone. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Shared Filter Cryptography Concrete Programs
set_option maxHeartbeats 2600000
variable {u : ℕ} {sel : Bool} {ρ : ℝ} {n Q r : ℕ → ℕ}

theorem diagonal {c : ℕ} {P : ℕ → ℕ → Prop}
    (h : ∀ n : ℕ → ℕ, (∀ i, n i ≤ (i+2)^c) → ∀ᶠ i in atTop, P i (n i)) :
    ∀ᶠ i in atTop, ∀ n ≤ (i+2)^c, P i n := by
  classical
  have pick (i : ℕ) : ∃ n ≤ (i+2)^c, P i n → ∀ j ≤ (i+2)^c, P i j := by
    by_cases ok : ∀ j ≤ (i+2)^c, P i j
    · exact ⟨0,Nat.zero_le _,fun _ => ok⟩
    push Not at ok
    obtain ⟨n,hn,bad⟩ := ok
    exact ⟨n,hn,fun hp => (bad hp).elim⟩
  choose n hn hh using pick
  filter_upwards [h n hn] with i hi using hh i hi

theorem tag_large (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) :
    Superlog fun i => a u (i,0) := by
  apply seed_superlog
  apply square_superlog
  intro i
  have e := Target.scale hr hr' hu (Nat.clog 2 (i+2)) (Nat.clog_pos (by decide) (by omega))
  exact e.1.trans e.2

def count (sel : Bool) (n : ℕ) := if sel then 0 else n

def upper (u : ℕ) (ρ : ℝ) (sel : Bool) (i : Index) (Q r : ℕ) : ℝ :=
  let t := shortDim u i
  let d := longDim u sel i
  let γ := samplingLoss t + error ρ t
  let ζ := (r:ℝ)*(samplingLoss d + error ρ d)
  let L := loss (a u i) (b u i) Q (Job.error (scale u i))
    (Job.loss (b u i) (scale u i) (power u i)) γ (missingLoss (b u i) ζ)
  let R := i.2*maskingLoss Q i.1 ζ + Q*tableLoss (i.2+2) Q Q ζ
  2*L + 2^(2*count sel i.2+1)*R + (Q.choose 2:ℝ)/2^i.1

theorem upper_pos (i : Index) (q k : ℕ) : 0 ≤ upper u ρ sel i q k := by
  unfold upper a b loss Job.loss Job.error missingLoss tableLoss maskingLoss samplingLoss error
  dsimp -failIfUnchanged only
  positivity

theorem table_le (j n i q : ℕ) {ζ : ℝ} (hz : 0 ≤ ζ) :
    n*maskingLoss q i ζ + q*tableLoss (n+2) q q ζ ≤
    j*maskingLoss q i ζ + q*tableLoss j (3*(n+2)+q+n*(i+1)) q ζ := by
  simp only [maskingLoss,tableLoss,GC.Nodes,Fintype.card_sum,Fintype.card_fin,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem vanishes (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ)
    (hn : PolyBounded n) (hq : PolyBounded Q) (hrep : PolyBounded r) :
    Negligible fun i => upper u ρ sel (i,n i) (Q i) (r i) := by
  let j := fun i => count sel (n i)
  have hj : PolyBounded j := hn.mono (by intro i; unfold j count; split <;> omega)
  have tag := tag_large hr hr' hu
  have high : Superlog fun i => 2^scale u (i,n i) := by
    intro g
    filter_upwards [tag g] with i hi
    apply hi.trans
    apply Nat.pow_le_pow_right (by decide)
    exact le_trans (show a u (i,0) ≤ power u (i,n i) by unfold power b a shortDim; dsimp; omega)
      (Nat.le_pow_clog (by decide) _)
  have space : Gap (fun i => b u (i,n i)) (fun i => power u (i,n i)) := by
    refine ⟨Eventually.of_forall (fun i => by dsimp only [power]; omega),?_⟩
    intro g
    filter_upwards [tag g] with i hi
    apply hi.trans
    apply Nat.pow_le_pow_right (by decide)
    unfold power b a shortDim
    dsimp
    omega
  apply schedule (o := fun i => 3*(n i+2)+Q i+n i*(i+1)) hr hr' hu hj hq
    (by fun_prop) hq hrep high space
  apply Eventually.of_forall
  intro i
  have eq : longDim u false (i,j i) = longDim u sel (i,n i) := by
    cases sel <;> simp [j,count,longDim]
  dsimp -failIfUnchanged only
  rw [abs_of_nonneg (upper_pos _ _ _),eq]
  unfold upper
  dsimp -failIfUnchanged only
  apply add_le_add_left
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_left (table_le (j i) (n i) i (Q i)
    (ζ := (r i:ℝ)*(samplingLoss (longDim u sel (i,n i))+error ρ (longDim u sel (i,n i))))
    (by unfold samplingLoss error; positivity)) (by positivity)

theorem uniform_bound (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) (c d e : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ n ≤ (i+2)^c,
      upper u ρ sel (i,n) ((i+2)^c) ((i+2)^d) ≤ 1/(i:ℝ)^e := by
  apply diagonal
  intro n hn
  have h := vanishes (sel := sel) hr hr' hu
    ((show PolyBounded (fun i => (i+2)^c) by fun_prop).mono hn)
    (Q := fun i => (i+2)^c) (by fun_prop) (r := fun i => (i+2)^d) (by fun_prop)
  filter_upwards [negligible_def.mp h e] with i hi using (le_abs_self _).trans hi
end CompactFE.Dynamic.Construction
