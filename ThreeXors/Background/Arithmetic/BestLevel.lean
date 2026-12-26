module
public import ThreeXors.Background.Library
public import ThreeXors.Compression.RunningTime.CircuitForOneEntry
public import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
public import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
public import Foundations.Circuit.OnBits
public import Foundations.Prob.Characters
public import Foundations.Prob.Pairwise
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Choosing the largest level of security, up to a bound, at which a hypothesis holds. This lets one construction serve
all levels at once. -/

open scoped Classical

noncomputable section
namespace Alt
open Filter Notions Pke Pke.Keys

/-- If some number up to b has the property Q, then one number m has it and is at least as large as all those. -/
theorem best (Q : ℕ → Prop) (b : ℕ) : ∃ m, ∀ S, S ≤ b → Q S → S ≤ m ∧ Q m := by
  classical
  exact ⟨Nat.findGreatest Q b, fun S le h => ⟨Nat.le_findGreatest le h, Nat.findGreatest_spec le h⟩⟩
end Alt
