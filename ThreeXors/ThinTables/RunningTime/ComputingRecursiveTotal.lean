module
public import FE.Base
public import ThreeXors.Pads.Tree.SizesOfSegments
public import Foundations.Circuit.Bilinear
public import Foundations.Math.Binomial
public import Foundations.Math.BorderedDet
public import Foundations.Math.Codes
public import Foundations.Math.Hasse
public import Foundations.Math.PolyFun
public import Foundations.Math.ReedSolomon
public import Foundations.Math.Span
public import Foundations.Math.Triangular
public import Foundations.Math.TwoPow
public import Foundations.PolyTime.Bits.Linear
public import Foundations.PolyTime.Bridge.FormulaProgram
public import Foundations.PolyTime.Bridge.Regime
public import Foundations.PolyTime.Calculus.Budget
public import Foundations.PolyTime.Circuit.Advice
public import Foundations.PolyTime.Circuit.LevelsClassW
public import Foundations.PolyTime.Program.Small
public import Foundations.PolyTime.Search.Draw
public import Foundations.PolyTime.Search.Interpolation
public import Foundations.PolyTime.Search.Kernel
public import Foundations.Prob.Hits
public import Foundations.Prob.Plant
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The sizes of the segments of the tree are given by a recursion whose depth is a constant (Construction 18.13), so
they can be computed in polynomial time. This is a step of Proposition 29.9(a). -/

open scoped Classical

noncomputable section

namespace Pke.Keys

open Filter Unif

variable {α : Type} {e : α → Unif.Tree}

/-- The total size of the first r segments is computable in polynomial time, if the exponent k and a bound R on r are
constants. The recursion is unrolled for each of the finitely many values of r. -/
theorem ptime_total {A b c r : α → ℕ} (hA : PTime e A) (hb : PTime e b) (hc : PTime e c) (k : ℕ) (hr : PTime e r)
    {R : ℕ} (le : ∀ a, r a ≤ R) : PTime e fun a => total (A a) (b a) (c a) k (r a) := by
  have fixed (i : ℕ) : PTime e fun a => total (A a) (b a) (c a) k i := by
    induction i with
    | zero => exact .const 0
    | succ i ih =>
      unfold total
      ptime
  exact .constCases (I := Fin (R + 1)) (i := fun a => ⟨r a, Nat.lt_succ_of_le (le a)⟩) (fun i => fixed i) hr

end Pke.Keys
