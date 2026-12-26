module
public import FE.Statement
public import FE.Base
@[expose] public section


/-!
# The circuit size of a map between types of bit strings

Circuits here have gates with two arguments, and a gate may be any function of these. A circuit is described by the
set of functions of the input that appear on its wires.
-/

noncomputable section

namespace Complexity



export Bits (Idx bit)


instance : Bits Unit := ⟨Empty, fun i => i.elim⟩

/-- The length in bits. -/
def len (α : Type) [Bits α] : ℕ := Nat.card (Idx α)




end Complexity
