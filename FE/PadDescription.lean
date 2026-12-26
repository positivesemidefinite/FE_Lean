module
public import FE.BatchTime
public import Shared.Complexity.PolyTime.Machine.Gates
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Generating obfuscator descriptions with exactly the requested
number of gates and output positions. Unused rows are zero. -/
noncomputable section
namespace CompactFE.Small
open Complexity Cryptography ThreeXors.Paper
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1600000
section
variable {l o s t : ℕ}
abbrev PortAt (l s : ℕ) := Fin l ⊕ F2 ⊕ Fin s
def raisePort (h : s ≤ t) (v : PortAt l s) : PortAt l t :=
  v.elim Sum.inl (Sum.elim (fun a => .inr (.inl a)) (fun j => .inr (.inr (Fin.castLE h j))))

def padRows (C : Gates (Fin l) (Fin o) s) (h : s ≤ t) : Gates (Fin l) (Fin t) t where
  op j := if hj : j.val < s then C.op ⟨j.val,hj⟩ else 0
  left j := if hj : j.val < s then raisePort h (C.left ⟨j.val,hj⟩) else .inr (.inl 0)
  right j := if hj : j.val < s then raisePort h (C.right ⟨j.val,hj⟩) else .inr (.inl 0)
  out j := if hj : j.val < o then raisePort h (C.out ⟨j.val,hj⟩) else .inr (.inl 0)

theorem padded_value (C : Gates (Fin l) (Fin o) s) (h : s ≤ t) (x : Str l) (g : Fin s) :
    (padRows C h).value x (Fin.castLE h g) = C.value x g := by
  induction g using WellFoundedLT.induction with
  | ind g ih =>
    have same (v : PortAt l s) :
        Gates.read x ((padRows C h).value x) (Fin.castLE h g) (raisePort h v) =
        Gates.read x (C.value x) g v := by
      rcases v with i|a|j
      · rfl
      · rfl
      · change (if Fin.castLE h j < Fin.castLE h g then _ else _) = (if j < g then _ else _)
        by_cases le : j < g
        · rw [if_pos (show Fin.castLE h j < Fin.castLE h g from le),if_pos le,ih j le]
        · rw [if_neg (show ¬Fin.castLE h j < Fin.castLE h g from le),if_neg le]
    rw [Gates.value_eq,Gates.value_eq C]
    simp only [padRows,Fin.val_castLE,dif_pos g.isLt,Fin.eta] at same ⊢
    rw [same,same]

theorem padded_run (C : Gates (Fin l) (Fin o) s) (h : s ≤ t) (x : Str l) (j : Fin t) :
    (padRows C h).run x j = if hj : j.val < o then C.run x ⟨j.val,hj⟩ else 0 := by
  rw [Gates.run_apply]
  by_cases hj : j.val < o
  · rw [dif_pos hj,Gates.run_apply]
    have same (v : PortAt l s) :
        (raisePort h v).elim x (Sum.elim id ((padRows C h).value x)) =
        v.elim x (Sum.elim id (C.value x)) := by
      rcases v with i|a|b
      exacts [rfl,rfl,padded_value C h x b]
    have eq : (padRows C h).out j = raisePort h (C.out ⟨j.val,hj⟩) := dif_pos hj
    rw [eq,same]
  · have eq : (padRows C h).out j = .inr (.inl 0) := dif_neg hj
    rw [dif_neg hj,eq]
    rfl
end

variable {α : Type} {e : α → Complexity.Tree} {l o s t : α → ℕ}
theorem padded_time {C : ∀ i, Gates (Fin (l i)) (Fin (o i)) (s i)}
    (hl : PTime e l) (ho : PTime e o) (ht : PTime e t)
    (hc : UGates e C) (h : ∀ i, s i ≤ t i) :
    PTime e fun i => describe (padRows (C i) (h i)) := by
  have hs := hc.size
  have op : PTime e (fun i => (C i).op) := PTime.lam (.fin hs) hc.op
  have L : PTime e (fun i => (C i).left) := PTime.lam (.fin hs) hc.left
  have R : PTime e (fun i => (C i).right) := PTime.lam (.fin hs) hc.right
  have O : PTime e (fun i => (C i).out) := PTime.lam (.fin ho) hc.out
  apply ptime_describe hl ht ht
  change PTime e (fun i => ((padRows (C i) (h i)).op,(padRows (C i) (h i)).left,
    (padRows (C i) (h i)).right,(padRows (C i) (h i)).out))
  unfold padRows raisePort
  ptime

end CompactFE.Small
