module
public import Shared.Cryptography.Definitions.NoisyEquations
public import Shared.Probability.Expectation
@[expose] public section

/-! The exact statistical experiment of Assumption 2.1, with no truncation
in the hypothesis. Residues receive the total mass of their integer fibres. -/
noncomputable section
namespace CompactFE
open Complexity Cryptography Filter

def ell (d : ℕ) := 8 * Nat.log 2 d
def modulus (d : ℕ) := 2 ^ ell d
instance (d : ℕ) : NeZero (modulus d) := ⟨by unfold modulus; positivity⟩
def samples (d : ℕ) := 4 * (d+1) * ell d
def level (ρ : ℝ) (d : ℕ) := ⌊(d : ℝ) ^ ρ⌋₊
def coins (d : ℕ) := Nat.clog 2 ((2*d^2+1)^samples d) + 2*d
def shortSeed (d : ℕ) := d * ell d + coins d
def longSeed (d : ℕ) := samples d * d * ell d + shortSeed d

def weight (d : ℕ) (z : ℤ) := Real.exp (-Real.pi * (z:ℝ)^2 / (d:ℝ)^2)

theorem weight_summable {d : ℕ} (hd : 0 < d) : Summable (weight d) := by
  let c := Real.pi / (d : ℝ) ^ 2
  have hc : 0 < c := by unfold c; positivity
  have h : Summable fun t : ℕ => Real.exp (-c * t) := by
    simpa using Real.summable_pow_mul_exp_neg_nat_mul 0 hc
  have hn : Summable fun t : ℕ => weight d t := by
    apply h.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    intro t
    rw [Int.cast_natCast, Real.exp_le_exp]
    have ht : (t : ℝ) ≤ (t : ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) t
    calc
      _ = -c * (t : ℝ)^2 := by unfold c; ring
      _ ≤ _ := mul_le_mul_of_nonpos_left ht (by linarith)
  apply summable_int_iff_summable_nat_and_neg.mpr
  exact ⟨hn, by simpa [weight] using hn⟩

def fibre (d : ℕ) (r : ZMod (modulus d)) : ℝ :=
  ∑' z : ℤ, if (z : ZMod (modulus d)) = r then weight d z else 0

theorem fibre_nonneg (d : ℕ) (r : ZMod (modulus d)) : 0 ≤ fibre d r :=
  tsum_nonneg fun z => by split_ifs <;> simp [weight, (Real.exp_pos _).le]

theorem normalizer_pos {d : ℕ} (hd : 0 < d) : 0 < ∑ r, fibre d r := by
  apply Finset.sum_pos' (fun r _ => fibre_nonneg d r)
  refine ⟨0, Finset.mem_univ _, ?_⟩
  let g := fun z : ℤ => if (z : ZMod (modulus d)) = 0 then weight d z else 0
  have h (z) : 0 ≤ g z := by unfold g; split_ifs <;> simp [weight, (Real.exp_pos _).le]
  have s : Summable g := (weight_summable hd).of_nonneg_of_le h (fun z => by
    unfold g; split_ifs <;> simp [weight, (Real.exp_pos _).le])
  exact s.tsum_pos h 0 (by simp [g, weight])

/-- The probability of each residue is the normalized sum over all its lifts. -/
def errors (d : ℕ) (hd : 0 < d) : Law (ZMod (modulus d)) :=
  .ofFinset Finset.univ (fun r => fibre d r / ∑ t, fibre d t)
    (fun r _ => div_nonneg (fibre_nonneg d r) (normalizer_pos hd).le)
    (by rw [← Finset.sum_div, div_self (normalizer_pos hd).ne'])

def experiment (d : ℕ) (hd : 0 < d) :=
  lwe (modulus d) d (samples d) (errors d hd)

/-- Only the power-of-four subsequence is assumed. The matrix and secret
are independent uniform draws, and the error coordinates are independent. -/
def Assumption21 (ρ : ℝ) : Prop :=
  ∀ᶠ i : ℕ in atTop,
    let d := 4^i
    (experiment d (by unfold d; positivity)).DecisionHard
      (2 ^ level ρ d) (1 / (2:ℝ) ^ level ρ d)

abbrev PublicMatrix (d : ℕ) := Matrix (Fin (samples d)) (Fin d) (ZMod (modulus d))
abbrev Reply (d : ℕ) := Fin (samples d) → ZMod (modulus d)

/-- Loss of a finite-coin implementation followed by any deterministic
truncation. The computational size is that of the composed test. -/
theorem finite_generator {d S : ℕ} {hd : 0 < d} {ε δ : ℝ}
    (hard : (experiment d hd).DecisionHard S ε)
    (impl : Law (PublicMatrix d × Reply d))
    (near : Close δ impl (experiment d hd).sample)
    {Y : Type} (out : PublicMatrix d × Reply d → Y) (test : Y → F2)
    (small : HasCirc (test ∘ out) S) :
    |(impl.map out).pr (fun x => test x = 1) -
      (((unif (PublicMatrix d)).prod (unif (Reply d))).map out).pr (fun x => test x = 1)|
      ≤ δ + ε := by
  let p := fun x => (test ∘ out) x = 1
  exact (abs_sub_le (impl.pr p) ((experiment d hd).sample.pr p) _).trans
    (add_le_add (near p) (hard _ small))

end CompactFE
