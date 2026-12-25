module
public import ThreeXors.Paper.General.Statements
public import Shared.Cryptography.Indist
@[expose] public section


/-! Appendix T and Section 3: turn a fresh random common string into part of
each individual published program. No trusted external setup is used. -/
noncomputable section
namespace CompactFE.Small
open Cryptography Complexity ThreeXors.Paper
open scoped Classical
variable {κ c₀ a₀ a : ℕ}
variable {O : ∀ p : ObfuscatorParameters κ c₀,
  Str (p.length a₀) → DescriptionObfuscator p.l p.t (p.length a₀) (p.length a₀)}

def publish (p : ObfuscatorParameters κ c₀) (O : Str (p.length a₀) →
    DescriptionObfuscator p.l p.t (p.length a₀) (p.length a₀)) (c : Description p.l p.t p.t) :=
  law fun w : Str (p.length a₀) × Str (p.length a₀) => (w.1,(O w.1).obf (c,w.2))

theorem finite (h : ObfuscationWorks κ c₀ a₀ a O)
    (p : ObfuscatorParameters κ c₀) (β : ℕ)
    (hyp : p.HypothesisFor a p.m β) :
    (∀ c, ((publish p (O p) c).pr fun w => ∃ x, (O p w.1).eval (w.2,x) ≠ c.run x)
        ≤ 1 / 2 ^ 2 ^ p.m) ∧
    (∀ c c', c.run = c'.run → Indist (2^β) (2^p.l / 2^β + 1 / 2 ^ 2 ^ p.m)
      (publish p (O p) c) (publish p (O p) c')) := by
  let good := fun w => (∀ ρ, (O p w).CorrectWith ρ) ∧
    ∀ t, p.HypothesisFor a p.m t → (O p w).Secure circuits (2 ^ t) (2 ^ p.l / 2 ^ t)
  have rare : (unif _).pr (fun w => ¬ good w) ≤ 1 / 2 ^ 2 ^ p.m := by
    rw [Law.pr_not]
    exact sub_le_comm.mp (h.good p)
  constructor
  · intro c
    apply le_trans _ rare
    unfold publish
    rw [law_prod, Law.pr_bind]
    rw [Law.pr_eq _ (fun w => ¬good w)]
    apply Law.ex_mono
    intro w
    by_cases hw : good w
    · simp only [hw, not_true_eq_false, if_false]
      apply le_of_eq
      rw [law, Law.pr_map]
      apply Law.pr_eq_zero
      rintro r ⟨x,hx⟩
      exact hx (hw.1 r c x)
    · simp only [hw, not_false_eq_true, if_true]
      exact Law.pr_le_one _ _
  · intro c c' eq
    apply Indist.law_prod_bad (by positivity) rare
    intro w hw
    have H : Indist (2^β) (2^p.l / 2^β)
        (law fun r => (O p w).obf (c,r)) (law fun r => (O p w).obf (c',r)) :=
      (not_not.mp hw).2 β hyp c c' eq
    exact H.map_proj ((IsProj.const w).prodMk IsProj.id)
end CompactFE.Small
