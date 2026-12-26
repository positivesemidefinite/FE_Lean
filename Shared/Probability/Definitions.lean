module
public import FE.Statement
public import FE.Base
@[expose] public section


/-!
# Finite probability distributions

A `Law α` is a probability distribution on `α` with finite support. The type `α` itself may be infinite. A random
variable is a function `X` on a type that carries a law `μ`, and its distribution is `μ.map X`. The probabilities are
arbitrary real numbers, and a law says nothing about how it can be sampled.

The laws on a type are exactly Mathlib's `PMF`s of finite support (`Law.equivPMF`, in `Shared.Probability.PMF`), but
their probabilities and expectations are real numbers and need no measurability. `Shared.Probability.Measure.Comparison`
identifies products, conditioning, independence and the standard laws with Mathlib's.
-/

noncomputable section


variable {α β γ ι : Type*}

namespace Law

/-! ## Probabilities -/






/-- The variance of a real random variable. -/
def variance (μ : Law α) (X : α → ℝ) : ℝ := μ.ex fun a => (X a - μ.ex X) ^ 2

/-! ## Building laws -/





/-- Experiments can be written in `do` notation. -/
instance : Monad Law where
  pure := Law.pure
  bind := Law.bind




open Classical in
/-- The law `μ` conditioned on `E`. It is meaningful only if `0 < μ.pr E`; otherwise it is `μ` itself. -/
protected def cond (μ : Law α) (E : α → Prop) : Law α :=
  if h : 0 < μ.pr E then
    ofFinset μ.support (fun a => μ.mass a * (if E a then 1 else 0) / μ.pr E)
      (fun a _ => div_nonneg (mul_nonneg (μ.mass_nonneg a) (by split_ifs <;> norm_num)) h.le)
      (by rw [← Finset.sum_div, ← ex_eq_sum_support]; exact div_self h.ne')
  else μ

end Law

/-! ## Standard laws -/




/-- A coin that shows `true` with probability `p`. A value of `p` outside `[0, 1]` counts as the nearer end. -/
def coin (p : ℝ) : Law Bool :=
  .ofFinset Finset.univ (fun b => if b then max 0 (min 1 p) else 1 - max 0 (min 1 p))
    (fun b _ => by cases b <;> simp) (by simp)

/-- A bit that is 1 with probability `p`. -/
def bernoulliBit (p : ℝ) : Law (ZMod 2) := (coin p).map fun b => if b then 1 else 0

/-- Independent bits, each of which is 1 with probability `p`. -/
def bernoulliBits (ι : Type*) [Finite ι] (p : ℝ) : Law (ι → ZMod 2) := (bernoulliBit p).iid ι

/-- The random set that contains each element independently with probability `p`. -/
def randomSubset (ι : Type*) [Fintype ι] (p : ℝ) : Law (Finset ι) :=
  ((coin p).iid ι).map fun b => Finset.univ.filter fun i => b i

/-- The number of successes in `n` independent trials with success probability `p`. -/
def binomial (n : ℕ) (p : ℝ) : Law ℕ := (randomSubset (Fin n) p).map Finset.card

/-! ## Statistical distance -/

/-- Statistical (total variation) distance: the largest difference between the probabilities of an event. -/
def statDist (μ ν : Law α) : ℝ := ⨆ E : α → Prop, |μ.pr E - ν.pr E|

/-- The two laws are within statistical distance `ε`. -/
def Close (ε : ℝ) (μ ν : Law α) : Prop := ∀ E : α → Prop, |μ.pr E - ν.pr E| ≤ ε

namespace Law

/-- `π` is a coupling of `μ` and `ν`. -/
def IsCoupling (π : Law (α × β)) (μ : Law α) (ν : Law β) : Prop := π.map Prod.fst = μ ∧ π.map Prod.snd = ν

/-- The probability that two independent samples are equal. -/
def collision (μ : Law α) : ℝ := μ.ex μ.mass

/-! ## Independence -/

variable {Ω : Type*}

/-- The random variables `X` and `Y` are independent. -/
def Indep (μ : Law Ω) (X : Ω → α) (Y : Ω → β) : Prop := (μ.map fun ω => (X ω, Y ω)) = (μ.map X).prod (μ.map Y)

/-- `X` and `Y` are independent given `Z`. In other words, `X → Z → Y` is a Markov chain. -/
def CondIndep (μ : Law Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : Prop :=
  ∀ z, 0 < μ.pr (Z · = z) → (μ.cond (Z · = z)).Indep X Y

/-- The random variables `X i` are mutually independent. -/
def MutuallyIndep [Finite ι] {α : ι → Type*} (μ : Law Ω) (X : ∀ i, Ω → α i) : Prop :=
  (μ.map fun ω i => X i ω) = pi fun i => μ.map (X i)

/-- Any `k` or fewer coordinates are independent and uniform. -/
def KWiseUniform [Finite α] [Nonempty α] (μ : Law (ι → α)) (k : ℕ) : Prop :=
  ∀ S : Finset ι, S.card ≤ k → (μ.map fun x (i : S) => x i) = unif (S → α)

/-- A random function is a universal hash function: distinct inputs collide with probability at most `1 / |β|`.
For a keyed family `h : K → α → β` with a uniform key, the random function is `law h`. -/
def IsUniversalHash [Finite β] (H : Law (α → β)) : Prop :=
  ∀ x y, x ≠ y → (H.pr fun h => h x = h y) ≤ 1 / Nat.card β

end Law

attribute [irreducible] Law.cond coin
