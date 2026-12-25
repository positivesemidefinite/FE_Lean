module
public import FE.RationalWeight
public import Shared.Complexity.PolyTime.Binary.Int
@[expose] public section


/-! Complexity of the rational weight calculation, using binary numerators
and denominators and unary precision and index inputs. -/
noncomputable section
namespace CompactFE.Approx
open Complexity
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
variable {α : Type} {e : α → Complexity.Tree} {d p t : α → ℕ} {x : α → ℚ}

@[ptime] theorem unit_time (h : PTime e p) : BTime e fun i => unit (p i) :=
  (BTime.const (1/2:ℚ)).powRat h

@[ptime] theorem arc_time (h : PTime e p) (a : BTime e x) :
    BTime e fun i => arc (p i) (x i) := by
  unfold arc
  polytime

@[ptime] theorem upper_time (h : PTime e p) : BTime e fun i => upperPi (p i) := by
  unfold upperPi
  polytime

@[ptime] theorem series_time (h : PTime e p) (a : BTime e x) :
    BTime e fun i => series (p i) (x i) := by
  unfold series
  polytime

@[ptime] theorem base_time (hd : PTime e d) (h : PTime e p) :
    BTime e fun i => base (d i) (p i) := by
  unfold base
  polytime

@[ptime] theorem approx_time (hd : PTime e d) (h : PTime e p) (ht : PTime e t) :
    BTime e fun i => approx (d i) (p i) (t i) :=
  (base_time hd h).powRat (by ptime)
end CompactFE.Approx
