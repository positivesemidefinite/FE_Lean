module
public import FE.Extension
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A choice of the direct small-program construction or its itemwise
extension. The choice is fixed with the topology and independent of the
private filling. -/
noncomputable section
namespace CompactFE.Dynamic
open Complexity Cryptography ThreeXors.Paper
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2300000
variable {κ c₀ a₀ z p m L β : ℕ} {I Y : Type} {run : I → Str p → Y}

inductive Method (κ c₀ : ℕ) {p : ℕ} {I Y : Type} (run : I → Str p → Y)
  | direct (J : Job κ c₀ run)
  | expanded (E : Extension κ c₀ run)

namespace Method

def print (M : Method κ c₀ run) (O : Obf κ c₀ a₀) : Printed run :=
  match M with
  | .direct J => J.print O
  | .expanded E => E.print O

def scale (M : Method κ c₀ run) (m L : ℕ) : Prop :=
  match M with
  | .direct J => m ≤ J.p.m ∧ J.p.l ≤ L
  | .expanded E => E.fail ≤ Job.error m

def conditions (M : Method κ c₀ run) (O : Obf κ c₀ a₀) (z m L β : ℕ) (ρ : ℝ) (cutoff : ℕ) : Prop :=
  match M with
  | .direct J => J.p.HypothesisFor z J.p.m β
  | .expanded E => E.Conditions O z (2^β) (Job.loss L m β) ρ cutoff

variable (M : Method κ c₀ run) {O : Obf κ c₀ a₀}
theorem correct_le (h : ObfuscationWorks κ c₀ a₀ z O) (hs : M.scale m L) :
    (M.print O).Correct (Job.error m) := by
  cases M with
  | direct J => exact J.correct_le h (show m ≤ J.p.m ∧ J.p.l ≤ L from hs).1
  | expanded E => exact fun i => (E.correct_print h i).trans hs

def From (ρ : ℝ) (cutoff : ℕ) := ∀ t ≥ cutoff, ∀ h, (experiment (4^t) h).DecisionHard
        (Concrete.hardness ρ (4^t)) (Concrete.error ρ (4^t))

theorem private_le {ρ : ℝ} {cutoff : ℕ} (h : ObfuscationWorks κ c₀ a₀ z O)
    (hs : M.scale m L) (hyp : M.conditions O z m L β ρ cutoff) (lwe : From ρ cutoff) :
    (M.print O).Private (2^β) (Job.loss L m β) := by
  cases M with
  | direct J =>
    change m ≤ J.p.m ∧ J.p.l ≤ L at hs
    exact J.private_le h hyp hs.1 hs.2
  | expanded E => exact E.private_print h hyp lwe
end Method
end CompactFE.Dynamic
