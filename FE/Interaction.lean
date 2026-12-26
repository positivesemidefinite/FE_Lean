module
public import FE.Statement
public import Shared.Probability.Birthday
public import FE.Labels
@[expose] public section


/-! Section 4.1 and Proposition 4.4. The transcript semantics are independent
of a representation of bounded observers. An observer's coins may be fixed. -/
noncomputable section
namespace CompactFE
open Complexity Cryptography
open scoped Classical
variable {X F K C Y P : Type}





/-- The test with v fixed as advice aborts at an inconsistent issuance,
even before the challenge. No conditioning on the announced pair. -/
def fixed (eval : F → X → Y) (v : X × X) (keys : F → Law K) (ct : Law C) :
    Play X F K C → Bool → ℝ
  | .halt a, seen => if a ∧ seen then 1 else 0
  | .ask f next, seen =>
    if Allowed eval f v then (keys f).ex fun k => fixed eval v keys ct (next k) seen else 0
  | .challenge w next, seen =>
    if seen = false ∧ w = v then ct.ex fun c => fixed eval v keys ct (next c) true else 0

theorem fixed_mass (eval : F → X → Y) (v : X × X) (keys : F → Law K) (enc : X → Law C)
    (i : Bool) (A : Play X F K C) (ok : X × X → Prop) (old : Option (X × X)) :
    (run eval keys enc i A ok old).mass (some v) =
      if ok v ∧ (old = none ∨ old = some v)
      then fixed eval v keys (enc (side i v)) A old.isSome else 0 := by
  induction A generalizing ok old with
  | halt a =>
    cases a <;> cases old <;> simp [run, fixed, Law.mass, Law.pr_pure, Option.filter]
    rename_i w
    by_cases hw : w = v
    · subst w; simp
    · by_cases ho : ok w <;> simp [ho,hw]
  | ask f next ih =>
    rw [run, Law.mass, Law.pr_bind, fixed]
    simp only [← Law.mass_def, ih]
    by_cases h : Allowed eval f v <;> by_cases ho : ok v <;>
      by_cases hw : old = none ∨ old = some v <;> simp [h,ho,hw]
  | challenge w next ih =>
    cases old with
    | some u => simp [run, fixed, Law.mass, Law.pr_pure]
    | none =>
      rw [run, Law.mass, Law.pr_bind, fixed]
      simp only [← Law.mass_def, ih]
      by_cases h : w = v
      · subst w; by_cases ho : ok v <;> simp [ho]
      · simp [h]

theorem fixed_couple (eval : F → X → Y) (v : X × X) (k₀ k₁ : F → Law K)
    (agree : ∀ f, Allowed eval f v → k₀ f = k₁ f)
    (ct : Law C) (A : Play X F K C) (seen : Bool) :
    fixed eval v k₀ ct A seen = fixed eval v k₁ ct A seen := by
  induction A generalizing seen with
  | halt => rfl
  | ask f next ih =>
    rw [fixed, fixed]
    by_cases h : Allowed eval f v
    · rw [if_pos h, if_pos h, agree f h]
      exact Law.ex_congr _ fun k => ih k seen
    · rw [if_neg h, if_neg h]
  | challenge w next ih =>
    rw [fixed, fixed]
    split_ifs
    · exact Law.ex_congr _ fun c => ih c true
    · rfl



def atPair (eval : F → X → Y) (A : P → Play X F K C) (i : Bool)
    (D : Law (Experiment P X F K C)) (v : X × X) : ℝ :=
  D.ex fun e => fixed eval v e.issue (e.encrypt (side i v)) (A e.pub) false

theorem accept_eq_sum [Fintype X] (eval : F → X → Y) (A : P → Play X F K C)
    (i : Bool) (D : Law (Experiment P X F K C)) :
    accept eval A i D = ∑ v, atPair eval A i D v := by
  unfold accept atPair
  rw [← Law.ex_sum]
  apply Law.ex_congr
  intro e
  let μ := run eval e.issue e.encrypt i (A e.pub) (fun _ => True) none
  have h : μ.pr (fun z => z ≠ none) = ∑ v : X × X, μ.mass (some v) := by
    rw [Law.pr_eq_sum, Finset.sum_filter, Fintype.sum_option]
    simp
  exact h.trans (Finset.sum_congr rfl fun v _ => by simp [μ, fixed_mass])

/-- Once a simulator uses a plaintext only via the complete output of
each requested function, its contribution to either side is identical. -/
structure Simulation (P F K C Y : Type) where
  pub : P
  issue : F → Y → Law K
  ct : Law C

def simulated (eval : F → X → Y) (A : P → Play X F K C) (i : Bool)
    (S : Law (Simulation P F K C Y)) (v : X × X) : ℝ :=
  S.ex fun s => fixed eval v (fun f => s.issue f (eval f (side i v))) s.ct (A s.pub) false

theorem simulated_eq (eval : F → X → Y) (A : P → Play X F K C)
    (S : Law (Simulation P F K C Y)) (v : X × X) :
    simulated eval A false S v = simulated eval A true S v := by
  apply Law.ex_congr
  intro s
  apply fixed_couple
  intro f h
  exact congrArg (s.issue f) h

/-- Proposition 4.4, adaptive part. The first loss is paid outside the sum. -/
theorem adaptive {n : ℕ} (eval : F → Str n → Y) (A : P → Play (Str n) F K C)
    (D H : Law (Experiment P (Str n) F K C)) (S : Str n × Str n → Law (Simulation P F K C Y))
    {a b : ℝ}
    (isolate : ∀ i, |accept eval A i D - accept eval A i H| ≤ a)
    (simulate : ∀ i v, |atPair eval A i H v - simulated eval A i (S v) v| ≤ b) :
    |accept eval A false D - accept eval A true D| ≤ 2*a + 2^(2*n+1)*b := by
  have pair (v) : |atPair eval A false H v - atPair eval A true H v| ≤ b + b := by
    apply (abs_sub_le _ (simulated eval A false (S v) v) _).trans
    exact add_le_add (simulate false v) (by rw [abs_sub_comm, simulated_eq]; exact simulate true v)
  have mid : |accept eval A false H - accept eval A true H| ≤ 2^(2*n+1)*b := by
    rw [accept_eq_sum, accept_eq_sum, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (fun v _ => pair v)).trans
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [Fintype.card_prod, Str, F2, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_succ, two_mul n, pow_add]
    exact le_of_eq (by ring)
  have t := (abs_sub_le (accept eval A false D) (accept eval A false H) (accept eval A true D))
  have u := abs_sub_le (accept eval A false H) (accept eval A true H) (accept eval A true D)
  have hi := isolate true
  rw [abs_sub_comm] at hi
  linarith [isolate false]

end CompactFE
