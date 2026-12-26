module
public import ThreeXors.IndependentFactors.Shifts.Reduction.ProgramVertices
public import Foundations.PolyTime.Calculus.Finset
public import Foundations.PolyTime.Calculus.Tagged
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! # Testing the support of a vector

Whether a binary vector is supported in a given set is decidable in polynomial time (`PDec.mem_cube`). This is used to
encode juntas. -/

open scoped Classical

noncomputable section

namespace Pke.Unif

open Pke.BiasedNoise.Shift

variable {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] {U : ∀ a, Finset (V a)}

/-- It is decidable whether a vector vanishes outside `U`. -/
@[ptime] theorem PDec.mem_cube [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] {b : ∀ a, V a → F2} (hb : PTime e b)
    (hU : PTime e U) : PDec e fun a => b a ∈ cube (U a) :=
  have := hb.listed
  PDec.congr (p := fun a => ∀ v, v ∉ U a → b a v = 0) (by ptime) fun _ => Obf.mem_cube

end Pke.Unif
