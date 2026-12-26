module
public import FE.Base
public import Foundations.Bits.DegreeSmul
public import Foundations.Bits.Renaming
public import Foundations.Bits.Strings
public import Foundations.Circuit.ClassW
public import Foundations.Math.Growth
public import Foundations.Notions.EveryLength
public import Foundations.Prob.Hiding
public import Foundations.Prob.Hits
public import Foundations.Prob.Independent
public import Foundations.Prob.MapsIn
public import Foundations.Prob.Plant
public import Foundations.Program.Closure
public import Foundations.Extra
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! # Affine functions that separate two strings

The weights θ in the proof of Lemma 17.14, which keep the masking strings of a team from depending on that team. -/

open scoped Classical

noncomputable section
namespace Pke.LocalGenerators
open Finset Function

/-- For strings `g` and `h` of `j` bits there is an affine function that is 1 at `g` and, if `h ≠ g`, is 0 at `h`. Its
`j + 1` coefficients are `co g h`, and the inner product with `ev c` evaluates it at `c`. -/
theorem exists_theta (j : ℕ) : ∃ (co : V j → V j → Option (Fin j) → F2) (ev : V j → Option (Fin j) → F2),
    (∀ c h, ∑ o, ev c o * co c h o = 1) ∧ ∀ c g, g ≠ c → ∑ o, ev c o * co g c o = 0 := by
  classical
  -- Pick a position b at which g and h differ, and take the function c ↦ 1 + g b + c b. If g = h, take the constant 1.
  have ex (g h : V j) : ∃ b : Option (Fin j), g ≠ h → ∃ i, b = some i ∧ g i ≠ h i := by
    by_cases e : g = h
    · exact ⟨none, fun h => absurd e h⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 e
      exact ⟨some i, fun _ => ⟨i, rfl, hi⟩⟩
  choose bit hb using ex
  let co (g h : V j) (o : Option (Fin j)) : F2 :=
    o.elim ((bit g h).elim 1 fun b => 1 + g b) fun b => if bit g h = some b then 1 else 0
  let ev (c : V j) (o : Option (Fin j)) : F2 := o.elim 1 c
  have val (c g h : V j) : ∑ o, ev c o * co g h o = (bit g h).elim 1 fun b => 1 + g b + c b := by
    rw [Fintype.sum_option]
    simp only [ev, co, Option.elim_none, Option.elim_some, one_mul]
    cases bit g h with
    | none => simp
    | some b => simp
  refine ⟨co, ev, fun c h => ?_, fun c g ne => ?_⟩
  · rw [val]
    cases bit c h with
    | none => rfl
    | some b => simp only [Option.elim_some]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · obtain ⟨i, e, hi⟩ := hb g c ne
    rw [val, e, Option.elim_some]
    rcases F2.eq_zero_or_one (g i) with a | a <;> rcases F2.eq_zero_or_one (c i) with b | b <;>
      rw [a, b] at hi ⊢ <;> first | exact absurd rfl hi | decide

end Pke.LocalGenerators
