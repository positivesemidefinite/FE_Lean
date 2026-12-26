module
public import FE.Compile
public import FE.OrderedWires
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A choice of the padding that can be computed given the wire list. -/
noncomputable section
namespace CompactFE.Small
open Cryptography Complexity Stretch
open scoped Classical
variable {X : Type} [Bits X] [AddCommGroup X] [LinearBits X] [Coded (Idx X)] {l : ℕ}

def ordered (h : len X ≤ l) : Padding X l := by
  let w := fun (x : X) (j : Fin l) => ((allOf (Idx X)).map (bits x))[j.val]?.getD 0
  refine ⟨w,readWires X h,?_,wires_proj _ _,?_⟩
  · rintro ⟨j,_⟩
    change (fun x => w x j) ∈ _
    unfold w
    simp only [List.getElem?_map]
    cases (allOf (Idx X))[j.val]? with
    | none => exact const_mem_inputs _
    | some i => exact bit_mem_inputs i
  · intro x
    apply (bitsEquiv X).injective
    simp only [readWires,AddEquiv.apply_symm_apply]
    funext j
    simp only [w,Fin.val_castLE,rank,List.getElem?_map,List.getElem?_idxOf (mem_allOf j)]
    rfl
end CompactFE.Small
