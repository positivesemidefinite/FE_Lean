module
public import FE.Statement
public import Shared.Cryptography.Definitions.NoisyEquations
public import Shared.Probability.Expectation
@[expose] public section

/-! The exact statistical experiment of Assumption 2.1, with no truncation
in the hypothesis. Residues receive the total mass of their integer fibres. -/
noncomputable section
namespace CompactFE
open Complexity Cryptography Filter







/-- Loss of a finite-coin implementation followed by any deterministic
truncation. The computational size is that of the composed test. -/
theorem finite_generator {d S : ℕ} {hd : 0 < d} {ε δ : ℝ}
    (hard : (experiment d hd).DecisionHard S ε)
    (impl : Law (PublicMatrix d × Reply d))
    (near : Close δ impl (experiment d hd).sample)
    {Y : Type} (out : PublicMatrix d × Reply d → Y) (test : Y → F2)
    (small : HasCirc (test ∘ out) S) :
    |(impl.map out).pr (fun x => test x = 1) -
      (((unif (PublicMatrix d)).prod (unif (Reply d))).map out).pr (fun x => test x = 1)|
      ≤ δ + ε := by
  let p := fun x => (test ∘ out) x = 1
  exact (abs_sub_le (impl.pr p) ((experiment d hd).sample.pr p) _).trans
    (add_le_add (near p) (hard _ small))

end CompactFE
