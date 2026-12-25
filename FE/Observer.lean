module
public import FE.Literals
@[expose] public section


/-! An observer with fixed public key and challenge randomness. The
adaptive experiment partitions into unconditional ordered-pair masses
even when the key laws depend on the index of the request. -/
noncomputable section
namespace CompactFE.Dialogue
open Cryptography Complexity
open scoped Classical
variable {X Y F K C : Type} {q : ℕ}

def monitor (eval : F → X → Y) (enc : X → C) (i : Bool) :
    Play X F K C → (X × X → Prop) → Option (X × X) → (q : ℕ) → Dialogue F K q
  | .halt a, ok, old, _ => .halt (a && old.any fun w => decide (ok w))
  | .ask _ _, _, _, 0 => .halt false
  | .ask f next, ok, old, q+1 => .ask f fun k =>
      monitor eval enc i (next k) (fun w => ok w ∧ Allowed eval f w) old q
  | .challenge w next, ok, none, q => monitor eval enc i (next (enc (side i w))) ok (some w) q
  | .challenge _ _, _, some _, _ => .halt false

theorem partition [Fintype X] (eval : F → X → Y) (enc : X → C) (i : Bool)
    (A : Play X F K C) (ok : X × X → Prop) (old : Option (X × X)) (R : Replies q F K) :
    (monitor eval enc i A ok old q).score R =
    ∑ v : X × X, if ok v ∧ (old = none ∨ old = some v)
      then (compile eval v (enc (side i v)) A old.isSome q).score R else 0 := by
  induction A generalizing ok old q with
  | halt a =>
    cases old with
    | none => simp [monitor,score,compile]
    | some w =>
      rw [Finset.sum_eq_single w]
      · by_cases hw : ok w <;> simp [monitor,score,compile,hw]
      · intro v _ h
        simp [Ne.symm h]
      · simp
  | ask f next ih =>
    cases q with
    | zero => simp [monitor,score,compile]
    | succ q =>
      rw [monitor,score]
      simp only [ih]
      rw [Law.ex_sum]
      apply Finset.sum_congr rfl
      intro v _
      by_cases ho : ok v <;> by_cases he : old = none ∨ old = some v <;>
        by_cases ha : Allowed eval f v <;> simp [compile,score,ho,he,ha]
  | challenge w next ih =>
    cases old with
    | some v => simp [monitor,score,compile]
    | none =>
      rw [monitor,ih, Finset.sum_eq_single w,Finset.sum_eq_single w]
      · simp [compile]
      · intro v _ h
        simp [compile,score,Ne.symm h]
      · simp
      · intro v _ h
        simp [Ne.symm h]
      · simp

theorem agree (eval : F → X → Y) (v : X × X) (c : C) (A : Play X F K C)
    (seen : Bool) (R R' : Replies q F K)
    (eq : ∀ a f, Allowed eval f v → R a f = R' a f) :
    (compile eval v c A seen q).score R = (compile eval v c A seen q).score R' := by
  induction A generalizing q seen with
  | halt => rfl
  | ask f next ih =>
    cases q with
    | zero => rfl
    | succ q =>
      rw [compile]
      split_ifs with h
      · rw [score,score,eq _ _ h]
        exact Law.ex_congr _ fun k => ih k seen _ _ (fun a => eq a.succ)
      · rfl
  | challenge w next ih =>
    rw [compile]
    split_ifs
    · exact ih c true R R' eq
    · rfl

/-- This equality justifies using a single challenge tape chosen before
the public key even if all the earlier answers affect the message pair. -/
theorem presample_challenge (eval : F → X → Y) (v : X × X) (A : Play X F K C)
    (R : F → Law K) (μ : Law C) (seen : Bool) :
    fixed eval v R μ A seen =
      μ.ex fun c => fixed eval v R (Law.pure c) A seen := by
  induction A generalizing seen with
  | halt => simp [fixed]
  | ask f next ih =>
    simp only [fixed]
    split_ifs
    · rw [Law.ex_comm]
      exact Law.ex_congr _ fun k => ih k seen
    · simp
  | challenge w next ih =>
    simp only [fixed]
    split_ifs
    · have h (B : Play X F K C) (ct ct' : Law C) :
          fixed eval v R ct B true = fixed eval v R ct' B true := by
        induction B with
        | halt => rfl
        | ask g n e => simp only [fixed,e]
        | challenge => simp [fixed]
      exact Law.ex_congr _ fun c => h (next c) μ (Law.pure c)
    · simp

theorem presampled [Fintype X] (eval : F → X → Y) (i : Bool)
    (A : Play X F K C) (R : F → Law K) {Z : Type} (μ : Law Z) (enc : Z → X → C)
    (bounded : Within A q) :
    (run eval R (fun x => μ.map fun z => enc z x) i A (fun _ => True) none).pr
      (fun z => z ≠ none) =
    μ.ex fun z => (monitor eval (enc z) i A (fun _ => True) none q).score (fun _ => R) := by
  rw [Law.pr_eq_sum,Finset.sum_filter,Fintype.sum_option]
  simp only [ne_eq, not_true_eq_false, if_false, reduceCtorEq, not_false_eq_true,
    if_true, zero_add, partition, Law.ex_sum, fixed_mass, true_or, and_self,
    Option.isSome_none]
  apply Finset.sum_congr rfl
  intro v _
  rw [presample_challenge,Law.ex_map]
  apply Law.ex_congr
  intro z
  exact (compile_score eval v _ A false R bounded).symm

end CompactFE.Dialogue
