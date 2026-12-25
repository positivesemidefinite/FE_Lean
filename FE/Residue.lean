module
public import FE.Dyadic
public import FE.RationalMass
public import Shared.Complexity.PolyTime.Calculus.Coded
@[expose] public section


/-! The decoder uses a canonical list of residues and rationally computed
weights. One extra bit in the denominator covers the approximation error. -/
noncomputable section
namespace CompactFE.Interval
open Cryptography Complexity
open scoped Classical
set_option maxHeartbeats 2700000
variable {d : ℕ}

def den (d : ℕ) := 2^coins d * 2 * (2*d^2)
def ticks (_hd : 0 < d) (r : ZMod (modulus d)) := Approx.table d (den d) r

theorem residue_table (hd : 0 < d) :
    Table (errors d hd) (sorted (clip d)) (2^coins d) (2*d^2) (den d) (ticks hd) := by
  refine ⟨by positivity,by simpa using clip_strict d,nodup_sorted _,le_rfl,
    by unfold den; positivity,fun x _ => Approx.table_bound hd _ x⟩

def sampler (hd : 0 < d) : Str (coins d) → Reply d :=
  sample (sorted (clip d)) (den d) (ticks hd) (samples d) (coins d)

theorem residue_good (hd : 0 < d) :
    Close (samplingLoss d) (law (sampler hd)) ((errors d hd).iid (Fin (samples d))) := by
  apply (sample_close (m := samples d) (residue_table hd)).mono
  unfold samplingLoss
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa using finite_tail hd
  · rw [coins,pow_add,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ((2*d^2+1)^samples d)
end CompactFE.Interval
