module
public import FE.Compile
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Specializing a fixed gate list to private data costs one gate per
description bit. The positions of both source wires are fixed even
when a private bit becomes a literal constant. -/
noncomputable section
namespace CompactFE.Small
open Cryptography Complexity ThreeXors.Paper
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2600000
variable {X : Type} [Bits X] {l t : ℕ}

abbrev Port (X : Type) [Bits X] (l t : ℕ) := (Idx X ⊕ Fin l) ⊕ F2 ⊕ Fin t

def plug (x : X) : Port X l t → Fin l ⊕ F2 ⊕ Fin t
  | .inl (.inl i) => .inr (.inl (bit i x))
  | .inl (.inr i) => .inl i
  | .inr w => .inr w

abbrev Template (X : Type) [Bits X] (l t : ℕ) := Gates (Idx X ⊕ Fin l) (Fin t) t

def specialize (C : Template X l t) (x : X) : Gates (Fin l) (Fin t) t where
  op := C.op
  left g := plug x (C.left g)
  right g := plug x (C.right g)
  out k := plug x (C.out k)

theorem run_specialize (C : Template X l t) (x : X) (v : Str l) :
    (specialize C x).run v = C.run (Sum.elim (bits x) v) := by
  have wire (w : F2 ⊕ Fin t → F2) (hw : ∀ b, w (.inl b) = b) (u : Port X l t) :
      (plug x u).elim v w = u.elim (Sum.elim (bits x) v) w := by
    rcases u with (i|i) | c | i
    exacts [hw _,rfl,rfl,rfl]
  have value : (specialize C x).value v = C.value (Sum.elim (bits x) v) := by
    apply Gates.value_unique
    intro g
    rw [Gates.value_eq]
    exact congrArg₂ (C.op g) (wire _ (fun _ => rfl) _).symm (wire _ (fun _ => rfl) _).symm
  funext k
  rw [Gates.run_apply,value]
  exact wire _ (fun _ => rfl) (C.out k)

theorem accesses (g : ℕ) (u : Port X l t) :
    ∃ i, (∀ x, Bridges.position g (plug x u) = i) ∧
      ∀ a, IsProj (fun x => Bridges.argument g (plug x u) a) := by
  rcases u with (i|i) | c | i
  · exact ⟨0,fun _ => rfl, fun _ => IsProj.id.bit i⟩
  · exact ⟨i.val,fun _ => rfl,fun _ => IsProj.const _⟩
  · exact ⟨0,fun _ => rfl,fun _ => IsProj.const _⟩
  · exact ⟨if i.val < g then l + i.val else 0,fun _ => rfl,fun _ => IsProj.const _⟩

theorem node_at (C : Template X l t) (g : ℕ) :
    ∃ (op : F2 → F2 → F2) (u v : Port X l t), ∀ x,
      Bridges.node (specialize C x) g = (op,plug x u,plug x v) := by
  by_cases a : g < t
  · exact ⟨_,_,_,fun x => Bridges.node_gate (specialize C x) ⟨g,a⟩⟩
  by_cases b : g < t + t
  · let i : Fin t := ⟨g-t,by omega⟩
    refine ⟨fun a _ => a,C.out i,C.out i,fun x => ?_⟩
    rw [show g = t+i.val by unfold i; dsimp; omega]
    exact Bridges.node_output (specialize C x) i
  · refine ⟨fun a _ => a,.inr (.inl 0),.inr (.inl 0),fun x => ?_⟩
    simp [Bridges.node,List.getD,List.getElem?_eq_none (by simpa using Nat.le_of_not_gt b :
      ((List.ofFn fun g => ((specialize C x).op g,(specialize C x).left g,(specialize C x).right g)) ++
        List.ofFn fun k => (fun a _ => a,(specialize C x).out k,(specialize C x).out k)).length ≤ g),plug]

theorem table_cost (C : Template X l t) (g j : ℕ) (a b : F2) :
    HasCirc (fun x => Bridges.table (specialize C x) g j a b) 1 := by
  obtain ⟨op,u,v,e⟩ := node_at C g
  obtain ⟨r,er,hr⟩ := accesses g u
  obtain ⟨s,es,hs⟩ := accesses g v
  simp only [Bridges.table,e,er,es,Bridges.chainStep]
  by_cases h : j = max r s
  · simp only [if_pos h]
    exact IsProj.op op (hr _) (hs _)
  · simp only [if_neg h]
    exact (IsProj.const _).hasCirc

theorem specialization_cost (C : Template X l t) :
    HasCirc (fun x => describe (specialize C x)) (4*(l+t+t)^2) := by
  apply Description.isProj_ofString.comp_circ
  have h : HasCirc (fun x => Bridges.describe (specialize C x)) (Fintype.card (Fin (4*(l+t+t)^2)) * 1) :=
    HasCirc.pi_const fun _ => table_cost C _ _ _ _
  simpa only [Fintype.card_fin,mul_one] using h

end CompactFE.Small
