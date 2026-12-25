module
public import FE.Masks
@[expose] public section


/-! Finite adaptive composition. A randomized test is a distribution over
actual bounded circuits, with its coins independent of the tested value. -/
noncomputable section
namespace CompactFE
open Cryptography Complexity
open scoped Classical
variable {X Y F K Z : Type} {S q : ℕ} {ε : ℝ}

def Testable [Bits X] (S : ℕ) (f : X → ℝ) : Prop :=
  ∃ D : Law {d : X → F2 // HasCirc d S}, ∀ x, f x = D.pr fun d => d.val x = 1

theorem Testable.bound [Bits X] {f : X → ℝ} (h : Testable S f)
    {μ ν : Law X} (close : Indist S ε μ ν) : |μ.ex f - ν.ex f| ≤ ε := by
  obtain ⟨D,rfl'⟩ := h
  simp only [funext rfl', Law.pr]
  rw [Law.ex_comm μ D, Law.ex_comm ν D]
  exact D.abs_ex_sub_le_const fun d => close _ d.property

/-- After all public advice is fixed, at most q more calls can take place.
An observer may stop early. K can include an obfuscation and all metadata. -/
inductive Dialogue (F K : Type) : ℕ → Type where
  | halt {q : ℕ} (a : Bool) : Dialogue F K q
  | ask {q : ℕ} (f : F) (next : K → Dialogue F K q) : Dialogue F K (q+1)

namespace Dialogue
abbrev Replies (q : ℕ) (F K : Type) := Fin q → F → Law K

def score : {q : ℕ} → Dialogue F K q → Replies q F K → ℝ
  | _, .halt a, _ => if a then 1 else 0
  | _+1, .ask f next, R => (R 0 f).ex fun k => (next k).score (fun i => R i.succ)

theorem range (A : Dialogue F K q) (R : Replies q F K) : A.score R ∈ Set.Icc (0:ℝ) 1 := by
  induction A with
  | halt a => cases a <;> simp [score]
  | ask f next ih =>
    rw [score]
    exact ⟨Law.ex_nonneg _ _ (fun k => (ih k _).1),Law.ex_le_const _ (fun k => (ih k _).2)⟩

/-- Replacing one sampled input to a reply requires a circuit only for
the continuation, with the previous history hardwired. -/
def Fits [Bits X] (S : ℕ) : {q : ℕ} → Dialogue F K q →
    (Fin q → F → X → Law K) → (Fin q → F → Law X) → Prop
  | _, .halt _, _, _ => True
  | _+1, .ask f next, post, orig =>
    Testable S (fun x => (post 0 f x).ex fun k => (next k).score
      (fun i g => (orig i.succ g).bind (post i.succ g))) ∧
    ∀ k, Fits S (next k) (fun i => post i.succ) (fun i => orig i.succ)

theorem exchange [Bits X] (A : Dialogue F K q)
    (post : Fin q → F → X → Law K) (orig alt : Fin q → F → Law X)
    (nonneg : 0 ≤ ε) (small : Fits S A post orig)
    (each : ∀ i f, Indist S ε (orig i f) (alt i f)) :
    |A.score (fun i f => (orig i f).bind (post i f)) -
     A.score (fun i f => (alt i f).bind (post i f))| ≤ q*ε := by
  induction A with
  | halt => simp [score]; positivity
  | @ask q f next ih =>
    rw [score, score, Nat.cast_succ, add_mul, one_mul, add_comm _ ε]
    refine (abs_sub_le _ _ _).trans (add_le_add (small.1.bound (each 0 f)) ?_)
    apply Law.abs_ex_sub_le_const
    intro x
    apply Law.abs_ex_sub_le_const
    intro k
    exact ih k _ _ _ (small.2 k) (fun i => each i.succ)

/-- Presample or sample on demand. The continuation may use every
previous answer in choosing its next function. -/
theorem presample [Finite Z] [Nonempty Z] (A : Dialogue F K q)
    (post : Fin q → F → Z → Law K) :
    ((unif (Fin q → Z)).ex fun z => A.score (fun i f => post i f (z i))) =
      A.score (fun i f => (unif Z).bind (post i f)) := by
  induction A with
  | halt => simp [score]
  | @ask q f next ih =>
    rw [← law_id, law_finCons]
    simp only [Law.ex_bind, Law.ex_map, law, score, Fin.cons_zero, Fin.cons_succ]
    apply Law.ex_congr
    intro z
    rw [Law.ex_comm]
    exact Law.ex_congr _ fun k => ih k (fun i => post i.succ)

/-- A dialogue with a fixed challenge answer can be extracted from a
complete observer. A repeated or inconsistent challenge is rejected. -/
def compile {C : Type} (eval : F → X → Y) (v : X × X) (c : C) :
    Play X F K C → Bool → (q : ℕ) → Dialogue F K q
  | .halt a, seen, _ => .halt (a && seen)
  | .ask _ _, _, 0 => .halt false
  | .ask f next, seen, q+1 =>
      if Allowed eval f v then .ask f (fun k => compile eval v c (next k) seen q) else .halt false
  | .challenge w next, seen, q =>
      if seen = false ∧ w = v then compile eval v c (next c) true q else .halt false

def Within {C : Type} : Play X F K C → ℕ → Prop
  | .halt _, _ => True
  | .ask _ _, 0 => False
  | .ask _ next, q+1 => ∀ k, Within (next k) q
  | .challenge _ next, q => ∀ c, Within (next c) q

theorem compile_score {C : Type} (eval : F → X → Y) (v : X × X) (c : C)
    (A : Play X F K C) (seen : Bool) (R : F → Law K) (h : Within A q) :
    (compile eval v c A seen q).score (fun _ => R) =
      fixed eval v R (Law.pure c) A seen := by
  induction A generalizing seen q with
  | halt => simp [compile,score,fixed]
  | ask f next ih =>
    cases q with
    | zero => simp [Within] at h
    | succ q =>
      rw [compile, fixed]
      split_ifs
      · rw [score]
        exact Law.ex_congr _ fun k => ih k seen (h k)
      · simp [score]
  | challenge w next ih =>
    rw [compile, fixed]
    split_ifs
    · exact ih c true (h c)
    · simp [score]

end Dialogue
end CompactFE
