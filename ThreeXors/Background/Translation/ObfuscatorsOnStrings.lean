module
public import ThreeXors.Background.Library
public import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
public import ThreeXors.Background.Translation.ObfuscatorsAndDescriptions
public import ThreeXors.Compression.RunningTime.CircuitForOneEntry
public import ThreeXors.IndependentFactors.RunningTime.NoiseFactorSites
public import ThreeXors.IndependentFactors.RunningTime.ShiftValidityTests
public import ThreeXors.IndependentFactors.RunningTime.SignatureForAllCodes
public import ThreeXors.IndependentFactors.ShallowCircuit.LabelAndFunctionCircuits
public import ThreeXors.IndependentFactors.Shifts.Hybrids.EntriesAndParts
public import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.PointwiseEvaluation
public import ThreeXors.Pads.Splitting.CombiningMovingWindows
public import ThreeXors.Pads.Tree.SizesOfSegments
public import ThreeXors.Pads.TwoPartDecomposition.StringsAsPolynomials
public import ThreeXors.PublicKeys.CompressingObfuscator.IndependentCopies
public import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
public import Foundations.Circuit.OnBits
public import Foundations.Prob.Characters
public import Foundations.Prob.Pairwise
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! An obfuscator in the sense of the proof (`Obf`) gives one in the sense of the working definitions (`ofObf`),
with the same correctness, size and security. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section

namespace GateRows
open ThreeXors ThreeXors.Bridge Pke Pke.Obf Pke.Keys Filter CircuitObfuscation

/-- The obfuscator of the working definitions, whose two maps each take their pair of arguments as one concatenated
string. -/
def ofObf {l t r b : ℕ} (O : Obf l t r b) : Obfuscator l t :=
  ⟨r, b, fun z : V (4 * (l + t + t) ^ 2 + r) => O.obf (left z, right z), fun z : V (b + l) => O.eval (left z, right z)⟩

/-- If the error is 0, it is perfectly correct. -/
theorem ofObf_keeps {l t r b : ℕ} {O : Obf l t r b} (errs : O.Errs 0) : (ofObf O).Keeps := fun c ρ x => by
  rw [append_fun, run_eq]
  have key (c : V (4 * (l + t + t) ^ 2)) (ρ : V r) (x : V l) :
      O.eval (left (Fin.append (O.obf (left (Fin.append c ρ), right (Fin.append c ρ))) x),
          right (Fin.append (O.obf (left (Fin.append c ρ), right (Fin.append c ρ))) x)) =
        Notions.Description.run (n := l) (s := t) (m := t) c x := by
    simp only [left_append, right_append]
    exact funext (errs.eq c ρ x)
  exact key c ρ x

/-- It has size T if both maps have at most T inputs, outputs and gates. -/
theorem ofObf_fits {l t r b T : ℕ} {O : Obf l t r b} (a : 4 * (l + t + t) ^ 2 + r ≤ T) (a' : b + l ≤ T) (a'' : t ≤ T)
    (obf : HasCirc O.obf T) (eval : HasCirc O.eval T) : (ofObf O).Fits T :=
  ⟨⟨a, le_trans (Nat.le_add_right b l) a',
      hasCircuit (hasCircuit_iff.2 (obf.comp_proj (f := fun z => (left z, right z)) (by fun_prop)))⟩,
    ⟨a', a'', hasCircuit (hasCircuit_iff.2 (eval.comp_proj (f := fun z => (left z, right z)) (by fun_prop)))⟩⟩

/-- It is S-secure if the given obfuscator is (S, 1/S)-secure. -/
theorem ofObf_hides {l t r b S : ℕ} {O : Obf l t r b} (h : O.Hides S (1 / S)) : (ofObf O).Hides S := fun c c' e => by
  rw [append_fun]
  rw [run_eq, run_eq] at e
  refine (LPN.ind_iff (full_bits _) (full_bits _)).2 (indistinguishable_iff.2 ?_)
  have key (c : V (4 * (l + t + t) ^ 2)) :
      (fun ρ : V r => O.obf (left (Fin.append c ρ), right (Fin.append c ρ))) = fun ρ => O.obf (c, ρ) := by
    simp only [left_append, right_append]
  have := h c c' e
  rw [← key c, ← key c'] at this
  exact this

end GateRows
