module
public import FE.RandomTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A decidable branch can select between machines with different
coin counts. Both machines need time bounds only on their own domains. -/
noncomputable section
namespace CompactFE.Machine
open Complexity Cryptography
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
variable {α : Type} {e : α → Complexity.Tree} {X : α → Type} [∀ i, Coded (X i)]
    {c : α → Prop} {μ : ∀ i, Law (X i)}

private theorem eval_branch {β : Type} {d : β → Complexity.Tree} {Y : β → Type}
    [∀ i, Coded (Y i)] (R : ∀ i, Σ n, Str n → Y i) (m : β → ℕ) (f : ∀ i, Str (m i) → Y i)
    (h : PTime (ext d fun i => Str (m i)) fun u => f u.1 u.2)
    (H : ∀ i, R i = ⟨m i,f i⟩) :
    PTime (ext d fun i => Str (R i).1) fun u => (R u.1).2 u.2 := by
  rw [funext H]
  exact h

theorem Sample.branch (hc : PDec e c)
    (yes : Sample (sub e c) fun u => μ u.1) (no : Sample (sub e fun i => ¬c i) fun u => μ u.1) :
    Sample e μ := by
  obtain ⟨m,f,hm,hf,F⟩ := yes
  obtain ⟨n,g,hn,hg,G⟩ := no
  let R (i) : Σ l, Str l → X i :=
    if h : c i then ⟨m ⟨i,h⟩,f ⟨i,h⟩⟩ else ⟨n ⟨i,h⟩,g ⟨i,h⟩⟩
  have E (i) : μ i = law (R i).2 := by
    by_cases h : c i
    · have H : R i = ⟨m ⟨i,h⟩,f ⟨i,h⟩⟩ := dif_pos h
      rw [H]; exact F ⟨i,h⟩
    · have H : R i = ⟨n ⟨i,h⟩,g ⟨i,h⟩⟩ := dif_neg h
      rw [H]; exact G ⟨i,h⟩
  have len : PTime e (fun i => (R i).1) := by
    apply hc.branch
    · exact hm.congr fun u => by simp only [R,dif_pos u.2]
    · exact hn.congr fun u => by simp only [R,dif_neg u.2]
  refine ⟨_,fun i => (R i).2,len,?_,E⟩
  let U := fun i => Str (R i).1
  have dec : PDec (ext e U) (fun u => c u.1) := hc.weaken
  apply dec.branch
  · have H := eval_branch (Y := fun i : Subtype c => X i.1) (fun u => R u.1) m f hf
      (fun u => dif_pos u.2)
    exact H.pull (fun u : {u : Σ i, U i // c u.1} => ⟨⟨u.1.1,u.2⟩,u.1.2⟩) PTree.self
  · have H := eval_branch (Y := fun i : {i // ¬c i} => X i.1) (fun u => R u.1) n g hg
      (fun u => dif_neg u.2)
    exact H.pull (fun u : {u : Σ i, U i // ¬c u.1} => ⟨⟨u.1.1,u.2⟩,u.1.2⟩) PTree.self
end CompactFE.Machine
