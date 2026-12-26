module
public import FE.OrderedWires
public import FE.Target
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The external garbled string has a canonical bit order, also on the
path for decoding arbitrary keys. Missing positions are filled with zero. -/
noncomputable section
namespace CompactFE.Dynamic
open Complexity Target Stretch
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1100000
section
variable {X : Type} [Bits X] [Coded (Idx X)]
def store (x : X) : BitsOut := (allOf (Idx X)).map (bits x)
def load (X : Type) [Bits X] [Coded (Idx X)] [AddCommGroup X] [LinearBits X] (s : BitsOut) : X :=
  (bitsEquiv X).symm fun i => s[(rank i).val]?.getD 0

@[simp] theorem load_store [AddCommGroup X] [LinearBits X] (x : X) : load X (store x) = x := by
  apply (bitsEquiv X).injective
  simp only [load,AddEquiv.apply_symm_apply]
  funext i
  simp only [store,rank,List.getElem?_map,List.getElem?_idxOf (mem_allOf i)]
  rfl
end

variable {α : Type} {e : α → Complexity.Tree} {X : α → Type}
    [∀ i, Bits (X i)] [∀ i, Coded (X i)] [∀ i, Coded (Idx (X i))]
theorem store_time (sp : PSpace e X) {x : ∀ i, X i} (hx : PTime e x) :
    PTime e (fun i => store (x i)) :=
  (PTime.allOf sp.idx).map (f := fun i => bits (x i)) (PTime.bits sp.read sp.idx hx).unlam

theorem load_time [∀ i, AddCommGroup (X i)] [∀ i, LinearBits (X i)] (sp : PSpace e X)
    {s : α → BitsOut} (hs : PTime e s) : PTime e (fun i => load (X i) (s i)) := by
  have I := sp.idx
  unfold load
  apply PTime.bitsEquiv_symm sp
  ptime

end CompactFE.Dynamic
