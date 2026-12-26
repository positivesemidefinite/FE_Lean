module
public import FE.Statement

@[expose] public section
/-!
# Turing machines

The deterministic multitape machine of the textbooks. It has a read-only input tape, finitely many work tapes that
are infinite in both directions, and a write-only output. This file uses only core Lean.
-/

namespace Complexity





namespace TuringMachine






/-- On the input `x`, no head of a work tape ever moves more than `s` cells from where it started. -/
def UsesSpace (M : TuringMachine) (x : List Bool) (s : Nat) : Prop :=
  ∀ t k, ((M.run x t).head k).natAbs ≤ s

end TuringMachine

end Complexity
