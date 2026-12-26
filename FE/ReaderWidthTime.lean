module
public import FE.TagBudget
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A reader's printed length can be obtained from the uniform printer
on a fixed tape. Every tape is in the support of the uniform law. -/
noncomputable section
namespace CompactFE.Machine
open Target Complexity Cryptography
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 900000
variable {α : Type} {e : α → Complexity.Tree} {w : α → ℕ}

theorem output_width {μ : ∀ i, Law (Str (w i))}
    (h : Sample e (fun i => (μ i).map Dynamic.string)) : PTime e w := by
  obtain ⟨m,g,hm,hg,H⟩ := h
  have empty : PTime e (fun i => (0 : Str (m i))) := by ptime
  have value : PTime e (fun i => g i 0) := hg.pull (fun i => ⟨i,0⟩) empty.ptree_ext
  refine value.length.congr fun i => ?_
  by_contra bad
  have a : 0 < (law (g i)).pr (fun z => w i ≠ z.length) := pr_unif_pos ⟨0,bad⟩
  rw [← H i] at a
  simp [Dynamic.string] at a

end CompactFE.Machine

namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
variable {κ c₀ a₀ u : ℕ} {sel : Bool}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)
variable {α : Type} {e : α → Complexity.Tree} {p : α → Index}

theorem reader_width_time (h : PPT (D.printReader O)) (hp : PTime e p)
    {f : ∀ i, Query (p i).2} (hf : PTime e f) :
    PTime e (fun i => (D.keyJob O (p i) (f i)).width) := by
  have K := Machine.long (dims hp u sel).2
  have L := hp.fst
  have z : PTime e (fun i => (0 : Str (k u sel (p i)))) := PTime.lam (.fin K) (.const 0)
  have j : PTime e (fun i => (0 : Str (p i).1)) := PTime.lam (.fin L) (.const 0)
  apply output_width (μ := fun i => (D.keyJob O (p i) (f i)).issue (0,.inl (0,0)))
  exact (sample_iff.2 h).pull (fun i => ⟨p i,(0,f i),0,0⟩)
    (PTree.node hp ((z.pair hf).pair (j.pair z)))

end CompactFE.Dynamic.Construction
