module
public import FE.Base
public import ThreeXors.Pads.Tree.DefinitionOfPads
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
public import Foundations.PolyTime.Circuit.Advice
public import Foundations.PolyTime.Circuit.LevelsClassW
public import Foundations.PolyTime.Program.Small
public import Foundations.PolyTime.Search.Interpolation
public import Foundations.PolyTime.Search.Kernel
public import Foundations.Prob.Hits
public import Foundations.Prob.Sample
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The statement that a tree has pads (`PadTree.Holds`) remains true with a larger bound on the circuits for the
factors, smaller distinguishers and a larger advantage (`PadTree.Holds.mono`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys

open Filter Notions

/-- Pads remain pads when all the bounds are weakened. -/
theorem PadTree.Holds.mono {X : Type} [Fintype X] [DecidableEq X] {T : PadTree X} {idx size size' s s' : ℕ} {ε ε' : ℝ}
    (h : T.Holds idx size s ε) (hs : size ≤ size') (hl : s' ≤ s) (he : ε ≤ ε') : T.Holds idx size' s' ε' :=
  fun D S A B _ _ hA hB =>
  let ⟨P, Q, hP, hQ, cP, cQ, hides⟩ := h D S A B hA hB
  ⟨P, Q, hP, hQ, cP.mono hs, cQ.mono hs, hides.mono hl he⟩

end Pke.Keys
