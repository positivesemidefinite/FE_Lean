module
public import FE.Combine
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! One-bit specialization of Lemma U.1, with explicit integer sizes.
The only inequalities on the table length, branching and precision
are collected in Fits. No mask or decomposition is an input. -/
noncomputable section
namespace CompactFE.Modular
open Filter
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000

def blocks (s j h : ℕ) := h * (2^j * players s) + 1
def width (s j h f : ℕ) := ratio s * f * growth (players s) (expansion s) j ^ h
def teams (s j h d : ℕ) := (d+1) * blocks s j h
def digestSize (s j h d f : ℕ) := (d+1) * width s j h f

structure Fits (s j h d K f : ℕ) : Prop where
  positive : 0 < f
  branches : 0 < j
  precision : d ≤ 2 ^ s.log2 ^ 5
  leaves : K ≤ 2^(j*h)
  room : width s j h f ≤ 2^s

theorem identity : ∀ᶠ s : ℕ in atTop, ∀ j h d K f, Fits s j h d K f →
    Nonempty (Identity K (2^d) (teams s j h d) f (digestSize s j h d f)
      (2^d * terms (2^d) (blocks s j h) d) (localCost (2^d) K f (blocks s j h) d)) := by
  filter_upwards [exact_referees] with s good
  intro j h d K f fit
  have pos : 0 < players s := Nat.two_pow_pos _
  have ep : 0 < expansion s := Nat.two_pow_pos _
  have long : 1 ≤ ratio s * f := Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) pos) fit.positive
  obtain ⟨B,_,_,card,⟨M⟩⟩ := merge_of_referees pos ep fit.branches h long fit.leaves
    (fun lam low high => good d fit.precision f lam fit.positive low (high.trans fit.room))
  haveI : NeZero (teams s j h d) := ⟨by unfold teams blocks; positivity⟩
  exact lookup (l := d) rfl M card rfl rfl

end CompactFE.Modular
