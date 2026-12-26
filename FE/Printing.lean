module
public import FE.OrderedPadding
public import FE.UniversalGenerator
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Independent scales for the public and per-circuit programs. The
guarantee on correctness does not use a security hypothesis at any size. -/
noncomputable section
namespace CompactFE.Dynamic
open Complexity Cryptography ThreeXors.Paper Small
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1700000
variable {κ c₀ a₀ z β : ℕ} {I X Y : Type} {run : I → X → Y}

abbrev Obf (κ c₀ a₀ : ℕ) := ∀ p : ObfuscatorParameters κ c₀,
  Str (p.length a₀) → DescriptionObfuscator p.l p.t (p.length a₀) (p.length a₀)

structure Job (κ c₀ : ℕ) (run : I → X → Y) where
  p : ObfuscatorParameters κ c₀
  compile : Compiler p.l p.t run

namespace Job
variable (J : Job κ c₀ run)
variable (O : Obf κ c₀ a₀)

def print : Printed run where
  width := len (Package J.p a₀)
  issue i := (pack J.p O J.compile i).map (ordered (X := Package J.p a₀) le_rfl).write
  eval s := unpack J.p O J.compile ((ordered (X := Package J.p a₀) le_rfl).read s)

variable {O : Obf κ c₀ a₀}
theorem correct (h : ObfuscationWorks κ c₀ a₀ z O) :
    (J.print O).Correct (1/2^2^J.p.m) := by
  intro i
  have good := h.good J.p
  let G := fun w => (∀ ρ, (O J.p w).CorrectWith ρ) ∧
    ∀ t, J.p.HypothesisFor z J.p.m t → (O J.p w).Secure circuits (2 ^ t) (2 ^ J.p.l / 2 ^ t)
  have rare : (unif _).pr (fun w => ¬ G w) ≤ 1 / 2 ^ 2 ^ J.p.m := by
    rw [Law.pr_not]
    exact sub_le_comm.mp good
  refine le_trans ?_ rare
  simp only [print,pack,publish,Law.pr_map]
  rw [law_prod,Law.pr_bind,Law.pr_eq _ (fun w => ¬G w)]
  apply Law.ex_mono
  intro w
  by_cases hw : G w
  · rw [if_neg (not_not.mpr hw)]
    apply le_of_eq
    rw [law,Law.pr_map]
    apply Law.pr_eq_zero
    intro r fail
    apply fail
    intro x
    rw [(ordered (X := Package J.p a₀) le_rfl).left _]
    exact (congrArg J.compile.output (hw.1 r (J.compile.code i) (J.compile.input x))).trans
      (J.compile.correct i x)
  · rw [if_pos hw]
    apply Law.pr_le_one

theorem secure (h : ObfuscationWorks κ c₀ a₀ z O) (hyp : J.p.HypothesisFor z J.p.m β) :
    (J.print O).Private (2^β) (2^J.p.l/2^β + 1/2^2^J.p.m) := by
  intro i j e
  exact ((works J.p h hyp J.compile).2 i j e).map_proj (ordered le_rfl).writeWire

def error (m : ℕ) := 1/(2:ℝ)^2^m
def loss (L m β : ℕ) := 2^L/(2:ℝ)^β + error m
theorem correct_le {m : ℕ} (h : ObfuscationWorks κ c₀ a₀ z O) (hm : m ≤ J.p.m) :
    (J.print O).Correct (error m) := by
  intro i
  apply (J.correct h i).trans
  unfold error
  gcongr <;> norm_num

theorem private_le {m L : ℕ} (h : ObfuscationWorks κ c₀ a₀ z O)
    (hyp : J.p.HypothesisFor z J.p.m β) (hm : m ≤ J.p.m) (hl : J.p.l ≤ L) :
    (J.print O).Private (2^β) (loss L m β) := by
  intro i j e
  apply Indist.mono (J.secure h hyp i j e) le_rfl
  unfold loss error
  gcongr <;> norm_num

def fromSize [Bits X] [AddCommGroup X] [LinearBits X] [Bits Y] [AddCommGroup Y] [LinearBits Y]
    (p : ObfuscatorParameters κ c₀) (pos : 0 < p.l) (ix : len X ≤ p.l)
    (oy : len Y ≤ p.t) (cost : ∀ i, HasCirc (run i) p.t) : Job κ c₀ run :=
  ⟨p,Small.compile pos ix oy cost⟩

end Job
end CompactFE.Dynamic
