module
public import FE.Base
public import ThreeXors.Compression.Encoding.NoiseSystemRequirements
public import ThreeXors.IndependentFactors.Rows.RowsAndTheirWindows
public import ThreeXors.Pads.Tree.TruncatedTree
public import Foundations.Bits.DegreeSmul
public import Foundations.Bridge.Oracle
public import Foundations.Bridge.PolySize
public import Foundations.Circuit.Bilinear
public import Foundations.Circuit.Degree
public import Foundations.Circuit.Select
public import Foundations.Math.Binomial
public import Foundations.Math.BorderedDet
public import Foundations.Math.Codes
public import Foundations.Math.Fold
public import Foundations.Math.Hasse
public import Foundations.Math.Log2
public import Foundations.Math.Loss
public import Foundations.Math.MvPolyFun
public import Foundations.Math.PolyFun
public import Foundations.Math.Rank
public import Foundations.Math.ReedSolomon
public import Foundations.Math.Span
public import Foundations.Math.Triangular
public import Foundations.Math.TwoPow
public import Foundations.Notions.EveryLength
public import Foundations.PolyTime.Bits.LinearHash
public import Foundations.PolyTime.Bits.Padding
public import Foundations.PolyTime.Bridge.FormulaProgram
public import Foundations.PolyTime.Circuit.Advice
public import Foundations.PolyTime.Circuit.LevelsClassW
public import Foundations.PolyTime.Circuit.RichAdvice
public import Foundations.PolyTime.Machine.Circuit
public import Foundations.PolyTime.Program.Small
public import Foundations.PolyTime.Search.Interpolation
public import Foundations.PolyTime.Search.Kernel
public import Foundations.Prob.Beside
public import Foundations.Prob.Guess
public import Foundations.Prob.HashGiven
public import Foundations.Prob.Hits
public import Foundations.Prob.Predict
public import Foundations.Prob.Queries
public import Foundations.Prob.Sample
public import Foundations.Prob.SharedCirc
public import Foundations.Prob.Stream
public import Foundations.Prob.Transpose
public import Foundations.Prob.Tree
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! # The hypotheses of the sharing

The sharing along the filtration (Theorem 20.26) uses pads and rows for the tree cut off at several depths.
`PadsAndRows` asks for both at every depth. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Filter Notions Pke.Keys

/-- At whatever depth the tree of the set system `σ` is cut off, it has pads of width `idx` and all its row schemes are
secure, against size `s` with advantage `ε`. -/
structure PadsAndRows {Nd X : Type} {C : Codes} [Fintype Nd] [Fintype X] [DecidableEq X] (σ : System Nd C X)
    (J V Jx : Type) [Fintype J] [Fintype V] [Fintype Jx] (lam idx s : ℕ) (ε : ℝ) : Prop where
  pad : ∀ d ≤ σ.last, ∃ size, (σ.padTree J d lam).Holds idx size s ε
  rows : ∀ d ≤ σ.last, ∀ D Sg S, Disjoint D Sg → (rows (σ.padTree J d lam) V Jx D Sg S).Holds idx s ε

end Pke.IndependentFactors
