module
public import FE.PadDescription
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A compiler for a family of functions from input bits to a coded
vector. The target gate budget may be chosen after obtaining the size
bound for the machine simulation. -/
noncomputable section
namespace CompactFE.Small
open Complexity Cryptography Machine ThreeXors.Paper
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1900000
section
variable {Y : Type} [Bits Y] [AddCommGroup Y] [LinearBits Y] [Coded (Idx Y)]
    {l s t : ℕ}

theorem correct_padding (C : Gates (Fin l) (Fin (len Y)) s) (h : s ≤ t)
    (hy : len Y ≤ t) (x : Str l) (y : Y)
    (correct : C.run x = (ordered (X := Y) le_rfl).write y) :
    (padRows C h).run x = (ordered hy).write y := by
  funext j
  rw [padded_run,correct]
  by_cases hj : j.val < len Y
  · rw [dif_pos hj]
    rfl
  · rw [dif_neg hj]
    change 0 = ((allOf (Idx Y)).map (Complexity.bits y))[j.val]?.getD 0
    rw [List.getElem?_eq_none (by rw [List.length_map,length_allOf]; exact not_lt.mp hj)]
    rfl
end

variable {α : Type} {e : α → Complexity.Tree} {l : α → ℕ}
    {Y : α → Type} [∀ i, Coded (Y i)] [∀ i, Bits (Y i)] [∀ i, Coded (Idx (Y i))]
    [∀ i, AddCommGroup (Y i)] [∀ i, LinearBits (Y i)]

theorem uniform_description (hl : PTime e l) (pos : ∀ i, 0 < l i) (sy : PSpace e Y)
    {f : ∀ i, Str (l i) → Y i} (hf : PTime (ext e fun i => Str (l i)) (fun s => f s.1 s.2)) :
    ∃ b : ℕ, ∀ t : α → ℕ, PTime e t → (∀ i, ((e i).size+1)^b ≤ t i) →
      ∃ (hy : ∀ i, len (Y i) ≤ t i) (d : ∀ i, Description (l i) (t i) (t i)),
        PTime e d ∧ ∀ i x, (d i).run x = (ordered (hy i)).write (f i x) := by
  let R := fun i => Str (l i)
  have hy := PTime.len sy.idx
  let g := fun i x => (ordered (X := Y i) le_rfl).write (f i x)
  have hg : PTime (ext e R) fun u => g u.1 u.2 :=
    write_time (sy.pull Sigma.fst PTree.self.fst) hy.weaken (fun _ => le_rfl) hf
  obtain ⟨s,C,H,eq⟩ := PTime.exists_uGates (f := g) hg (.fin hl) (.fin hy)
  obtain ⟨b,hb⟩ := (hy.addNat H.size).pbound
  refine ⟨b,fun t ht B => ?_⟩
  have E (i) := (hb i).trans (B i)
  have Yt (i) : len (Y i) ≤ t i := (Nat.le_add_right _ _).trans (E i)
  have St (i) : s i ≤ t i := (Nat.le_add_left _ _).trans (E i)
  refine ⟨Yt,fun i => describe (padRows (C i) (St i)),padded_time hl hy ht H St,fun i x => ?_⟩
  rw [run_describe (pos i)]
  exact correct_padding (C i) (St i) (Yt i) x _ (congrFun (eq i) x)

end CompactFE.Small
