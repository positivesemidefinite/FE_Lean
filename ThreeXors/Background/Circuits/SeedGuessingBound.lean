module
public import ThreeXors.PublicKeys.CompressingObfuscator.ObfuscatorsAndGenerators
public import Foundations.Bits.Blocks
public import Foundations.Bits.Field
public import Foundations.Circuit.Local
public import Foundations.Circuit.MajoritySize
public import Foundations.Math.Fold
public import Foundations.Math.Loss
public import Foundations.Math.MvPolyFun
public import Foundations.Math.Rank
public import Foundations.Notions.Obfuscation
public import Foundations.PolyTime.Bits.Compare
public import Foundations.PolyTime.Bits.LinearHash
public import Foundations.PolyTime.Bits.Padding
public import Foundations.PolyTime.Bridge.Regime
public import Foundations.PolyTime.Circuit.RichAdvice
public import Foundations.Prob.Beside
public import Foundations.Prob.Hash
public import Foundations.Prob.Keeps
public import Foundations.Prob.Plant
public import Foundations.Prob.Queries
public import Foundations.Prob.ShiftedCopies
public import Foundations.Prob.Stream
public import Foundations.Prob.Tree
public import Foundations.Prob.XorLemma
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! # A secure generator has a long key

The remark after Definition 12.26. A generator on n bits cannot have much more than n bits of security, since a test can
guess the key. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.BiasedNoise

open Pke.Keys

/-- If a generator that stretches n bits by one bit is (S, 1/S)-pseudorandom, where S ≥ 4(n + 1), then S ≤ 2^(n + 1).
The test compares its input with the output on the zero key. -/
theorem step_le_two_pow {n c S : ℕ} {G : V n → V n × F2} (h : Step n c S (1 / S) G) (large : 4 * (n + 1) ≤ S) :
    S ≤ 2 ^ (n + 1) := by
  classical
  have test := h.secure _ ((hasCirc_eq_const (G 0)).mono (by simp; omega))
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not, pr_law] at test
  have seed : ((unif (V n)).pr (· = 0)) ≤ (unif (V n)).pr fun x => G x = G 0 := Law.pr_mono _ fun _ eq => eq ▸ rfl
  rw [pr_unif_eq] at test seed
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat] at test seed
  have half : (1 : ℝ) / 2 ^ n = 1 / (2 ^ n * 2) + 1 / (2 ^ n * 2) := by field_simp; ring
  have le : (1 : ℝ) / (2 ^ n * 2) ≤ 1 / S := by linarith [le_of_abs_le test]
  have pos : (0 : ℝ) < S := by exact_mod_cast lt_of_lt_of_le (by omega) large
  exact_mod_cast (one_div_le_one_div (by positivity) pos).1 le

end Pke.BiasedNoise
