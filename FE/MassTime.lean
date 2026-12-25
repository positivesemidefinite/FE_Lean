module
public import FE.WeightTime
public import FE.RationalMass
public import Shared.Complexity.PolyTime.Binary.ZMod
@[expose] public section


/-! Complexity of the complete residue table, including the normalizer.
The cardinality of the modulus is polynomial in the dimension. -/
noncomputable section
namespace CompactFE.Approx
open Complexity
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1700000
variable {α : Type} {e : α → Complexity.Tree} {d R M : α → ℕ}
    {r : ∀ i, ZMod (modulus (d i))}

@[ptime] theorem places_time (h : PTime e R) : PTime e fun i => places (R i) := by
  unfold places
  ptime

@[ptime] theorem radius_time (hd : PTime e d) (hq : PTime e (fun i => modulus (d i)))
    (hM : BTime e M) : PTime e fun i => radius (d i) (M i) := by
  unfold radius
  exact (hd.powConst 2).addNat ((BTime.const 2).clog (((BTime.const 12).mulNat hq.btime).mulNat hM))

@[ptime] theorem lower_time (hd : PTime e d) (hq : PTime e (fun i => modulus (d i)))
    (h : PTime e R) (hr : PTime e r) :
    BTime e fun i => lower (d i) (R i) (r i) := by
  simp only [lower,partialSum,Int.natAbs_neg,← Int.natCast_succ,Int.natAbs_natCast]
  polytime

theorem total_time (hd : PTime e d) (hq : PTime e (fun i => modulus (d i)))
    (h : PTime e R) : BTime e fun i => total (d i) (R i) := by
  unfold total
  refine BTime.addRat (BTime.sumRat (f := fun i r => lower (d i) (R i) r)
    (PTime.univ (.zmod hq)) (lower_time hd.weaken hq.weaken h.weaken PTime.var)) ?_
  exact hq.btime.natCastRat.mulRat ((BTime.const (6:ℚ)).mulRat (unit_time h))

theorem table_time (hd : PTime e d) (hq : PTime e (fun i => modulus (d i)))
    (hM : BTime e M) (hr : PTime e r) :
    BTime e fun i => table (d i) (M i) (r i) := by
  have H := radius_time hd hq hM
  simp only [table,← Int.floor_toNat]
  exact (((lower_time hd hq H hr).divRat (total_time hd hq H)).mulRat hM.natCastRat).floorRat.toNat
end CompactFE.Approx
