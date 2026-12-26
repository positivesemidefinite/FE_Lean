module
public import FE.Timings
public import FE.Dyadic
public import Shared.Complexity.PolyTime.Binary.ZMod
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The bit order of the dyadic seed and the residue alphabet
are computed without advice. -/
noncomputable section
namespace CompactFE.Machine
open Complexity Interval Cryptography
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2700000
variable {α : Type} {e : α → Complexity.Tree} {d : α → ℕ}

theorem order (p : ℕ) (x : Str p) :
    (number p x).val = ∑ i : Fin p, 2^(p-1-i.val)*(x i).val := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Fin.sum_univ_succ]
    have h : (number (p+1) x).val = (number p (Fin.tail x)).val + 2^p*(x 0).val := rfl
    rw [h,ih,add_comm]
    simp only [Fin.val_zero,Nat.add_sub_cancel,Nat.sub_zero,Fin.val_succ,Fin.tail]
    apply congrArg (2^p*(x 0).val + ·)
    apply Finset.sum_congr rfl
    intro i _
    rw [show p-1-i.val = p-(i.val+1) by omega]

theorem number_time (hd : PTime e d) {x : ∀ i, Str (d i)} (h : PTime e x) :
    BTime e (fun i => (number (d i) (x i)).val) := by
  simp only [order]
  have ix := Listed.fin hd
  refine BTime.sumNat (f := fun a (i : Fin (d a)) => 2^(d a-1-i.val)*(x a i).val) (PTime.univ ix) ?_
  exact BTime.mulNat ((BTime.const 2).powNat (by ptime)) h.unlam.zmodVal.btime

theorem modulus_time (hd : PTime e d) : PTime e fun i => modulus (d i) := by
  refine PTime.powNat (.const 2) (bits hd) (((hd.addNat (.const 1)).powConst 8).pbound.of_le fun i => ?_)
  dsimp -failIfUnchanged only
  unfold ell
  rw [pow_mul']
  apply Nat.pow_le_pow_left
  by_cases h : d i = 0
  · simp [h]
  exact (Nat.pow_log_le_self 2 h).trans (Nat.le_succ _)

end CompactFE.Machine
