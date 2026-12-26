module
public import ThreeXors.Compression.RunningTime.PolynomialTimeFamilies
public import ThreeXors.PublicKeys.Encryption.RepresentationOnStrings
public import Foundations.Bits.Blocks
public import Foundations.Bits.Field
public import Foundations.Bridge.Written
public import Foundations.Circuit.Local
public import Foundations.Circuit.MajoritySize
public import Foundations.Math.Diagonal
public import Foundations.Math.Fold
public import Foundations.Math.Loss
public import Foundations.Math.MvPolyFun
public import Foundations.Math.Rank
public import Foundations.Notions.EveryLength
public import Foundations.PolyTime.Bits.Compare
public import Foundations.PolyTime.Bits.LinearHash
public import Foundations.PolyTime.Bits.Padding
public import Foundations.PolyTime.Calculus.Budget
public import Foundations.PolyTime.Circuit.RichAdvice
public import Foundations.Prob.Beside
public import Foundations.Prob.Exceptional
public import Foundations.Prob.Hash
public import Foundations.Prob.Keeps
public import Foundations.Prob.Plant
public import Foundations.Prob.ShiftedCopies
public import Foundations.Prob.Stream
public import Foundations.Prob.Tree
public import Foundations.Prob.Wrapped
public import Foundations.Prob.XorLemma
public import Foundations.Machines
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! # Turing machines for a scheme

Suppose that all lengths of a polynomial-time family of schemes are given by one expression in the security parameter.
Then it is a scheme on strings whose three maps are computed by polynomial-time machines
(`UCca.exists_stringEncryption`), with the same correctness and security. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.IndependentFactors

open Filter Notions Pke.Keys Unif

/-- A polynomial-time family whose lengths are all `P` is a polynomial-time scheme on strings. It is CCA-secure at `S`
whenever the family is. -/
theorem UCca.exists_stringEncryption {P : Crypto.LenExpr}
    {E : ∀ t, Cca.System (V (P.eval t)) (V (P.eval t)) (V (P.eval t)) F2 (V (P.eval t))} (h : UCca Coded.enc E) :
    ∃ E' : StringEncryption 1, (PolyTime E'.key ∧ PolyTime E'.enc ∧ PolyTime E'.dec) ∧
      ∀ t S : ℕ, (E t).Correct (1 / S) → (E t).Secure S (1 / S) → E'.CCAAt t S := by
  obtain ⟨hP, -, -, -, key, encrypt, decrypt⟩ := h
  -- Only the message has to be renamed, from a bit to a string of length one.
  let φ : F2 ≃ V 1 := (Equiv.funUnique (Fin 1) F2).symm
  have hφ : IsRenaming φ := ⟨IsProj.pi fun _ => .id, IsProj.apply _, by simp⟩
  refine ⟨Cca.onStrings E (fun _ => .refl _) (fun _ => .refl _) (fun _ => .refl _) (fun _ => φ) fun _ => .refl _,
    ⟨polyTime_of_ptime key, polyTime_of_ptime (la := (P.add (.const 1)).add P) ?_,
      polyTime_of_ptime (la := P.add P) (lb := .add (.const 1) (.const 1)) ?_⟩, fun t S correct secure =>
    ⟨Cca.onStrings_correct _ _ _ _ _ _ correct, Cca.onStrings_secure _ _ _ _ _ _ (.refl _) hφ (.refl _) secure⟩⟩
  · change PTime (ext Coded.enc fun t => V (P.eval t + 1 + P.eval t)) fun p =>
      (E p.1).enc (left (left p.2)) (right (left p.2) 0) (right p.2)
    ptime
  · change PTime (ext Coded.enc fun t => V (P.eval t + P.eval t)) fun p => Fin.append
      (fun _ : Fin 1 => ((E p.1).dec (left p.2) (right p.2)).1) fun _ : Fin 1 => ((E p.1).dec (left p.2) (right p.2)).2
    ptime

/-- Polynomial time is preserved by a change of the index `φ` that takes polynomial time. -/
theorem UCca.pull {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {ω k r c : α → ℕ}
    {E : ∀ a, Cca.System (V (ω a)) (V (k a)) (V (r a)) F2 (V (c a))} (h : UCca e E) (φ : α' → α)
    (hφ : PTree e' fun a => e (φ a)) : UCca e' fun a => E (φ a) :=
  ⟨h.secret.pull φ hφ, h.key_len.pull φ hφ, h.coins.pull φ hφ, h.text.pull φ hφ, h.key.pull _ (hφ.ext_map _),
    h.enc.pull _ (hφ.ext_map _), h.dec.pull _ (hφ.ext_map _)⟩

end Pke.IndependentFactors
