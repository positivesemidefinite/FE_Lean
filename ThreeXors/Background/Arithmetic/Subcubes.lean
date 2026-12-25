module
public import Foundations.Bits.Coeff
public import Foundations.Circuit.Majority
public import Foundations.Math.BinomialMod2
public import Foundations.Math.MatrixRank
public import Foundations.Prob.Hiding
public import Foundations.Extra
@[expose] public section


/-! Defines, for a finite set `U` of coordinates, the subcube of vectors over F2 that vanish outside `U` (`cube`),
and the restriction of a vector to `U`, which sets its other coordinates to zero (`restrictTo`). -/

open scoped Classical

noncomputable section

namespace Pke.Obf

open Finset

variable {V : Type}

/-- The vectors that are zero at every coordinate not in `U`. -/
def cube [Fintype V] [DecidableEq V] (U : Finset V) : Finset (V → F2) := {b | ∀ v ∉ U, b v = 0}

/-- The vector equal to `c` on `U` and zero off `U`. -/
def restrictTo [DecidableEq V] (U : Finset V) (c : V → F2) : V → F2 := fun v => if v ∈ U then c v else 0

end Pke.Obf
