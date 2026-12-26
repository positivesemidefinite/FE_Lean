module
public import ThreeXors.Background.Circuits.AffineMapsOfGroups
public import ThreeXors.Background.Circuits.UniversalTopology
public import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
public import ThreeXors.Background.Translation.PositionsFromStrings
public import ThreeXors.Compression.RunningTime.CircuitForOneEntry
public import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
public import ThreeXors.IndependentFactors.RunningTime.RelabeledSetSystems
public import ThreeXors.PublicKeys.KeyEncapsulation.RunningTimeOfChain
public import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
public import ThreeXors.ThinTables.RunningTime.ListingTreePaths
public import ThreeXors.ThreeObjects.HintProblem.HiddenBitsOfKey
public import ThreeXors.ThreeObjects.InvertingToDistinguishing.ReadingKeysAndSamples
public import Foundations.Prob.Characters
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! With a key of n = 2^u bits, a factor C log⁶ n is eventually below n^(1/d). This is how the reductions absorb
logarithmic factors in the number of outputs. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace FewSamples
open Pke KeySearch SampleTests LongLabels CellTable LocalSamples ThreeXors.Bridge ThreeXors.Split Pke.LocalGenerators
variable {u : ℕ}

/-- C u⁶ ≤ 2^(u/d), from an explicit value of u on. -/
theorem sixth_power_le_two_pow {d : ℕ} (hd : 0 < d) {C : ℕ} (h : d * (600 + C * (2 * d) ^ 6) ≤ u) :
    C * u ^ 6 ≤ 2 ^ (u / d) := by
  have v1 : 600 + C * (2 * d) ^ 6 ≤ u / d := (Nat.le_div_iff_mul_le hd).2 (by rwa [mul_comm])
  have lt : u < d * (u / d + 1) := Nat.lt_mul_div_succ u hd
  generalize u / d = v at *
  have u2 : u ≤ 2 * d * v := by grind
  have b := fourth_power_le_two_pow (u := v) (by omega)
  have v0 : 0 < v := by omega
  calc C * u ^ 6 ≤ C * (2 * d * v) ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u2 6)
    _ = C * (2 * d) ^ 6 * v ^ 6 := by ring
    _ ≤ v * v ^ 6 := Nat.mul_le_mul_right _ (by omega)
    _ = v ^ 7 := by ring
    _ ≤ v ^ 8 := Nat.pow_le_pow_right v0 (by omega)
    _ = v ^ 4 * v ^ 4 := by ring
    _ ≤ 2 ^ (v / 8) * 2 ^ (v / 8) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ 2 ^ v := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)

end FewSamples
