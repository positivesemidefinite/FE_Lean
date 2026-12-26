module
public import FE.LocalPiece
@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! An arbitrary input projection can be identified by its value on
zero and the singleton vectors, including constant input positions. -/
noncomputable section
namespace CompactFE.Topology.Local
open Complexity Cryptography Machine Dynamic AnyInput Stretch
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2600000
variable {p n k d l : ℕ} {Γ : Type} [Fintype Γ] [Coded Γ]

def test (i : Option (Fin p)) : Str p := fun j => if i = some j then 1 else 0
def read (w : Wire p) (x : Str p) := w.elim id x

theorem separate (v w : Wire p) (h : ∀ i, read v (test i) = read w (test i)) : v = w := by
  rcases v with v|v <;> rcases w with w|w
  · exact congrArg Sum.inl (h none)
  · have a := h none
    have b := h (some w)
    simp [read,test] at a b
    simp [a] at b
  · have a := h none
    have b := h (some v)
    simp [read,test] at a b
    simp [← a] at b
  · by_cases eq : v = w
    · rw [eq]
    · have a := h (some v)
      simp [read,test,eq] at a

def port {f : Str p → Str n} (h : IsProj f) (j : Fin n) : Wire p :=
  Classical.choose (show ∃ v : Wire p, ∀ x, read v x = f x j from by
    rcases h ⟨j,()⟩ with ⟨⟨k,_⟩,eq⟩|⟨c,eq⟩
    · exact ⟨.inr k,fun x => congrFun eq x⟩
    · exact ⟨.inl c,fun x => congrFun eq x⟩)

theorem port_correct {f : Str p → Str n} (h : IsProj f) (j : Fin n) (x : Str p) :
    read (port h j) x = f x j := by
  unfold port
  generalize_proofs H
  exact Classical.choose_spec H x

section
variable {α : Type} {e : α → Complexity.Tree} {p n k d l : α → ℕ} {D : ∀ i, Draw (d i)}
    {j : ∀ i, Fin (longSeed (d i))} {x : ∀ i, Str (p i)}

theorem port_time (hp : PTime e p) (hn : PTime e n)
    {f : ∀ i, Str (p i) → Str (n i)} (h : ∀ i, IsProj (f i))
    (hf : PTime (ext e fun i => Str (p i)) fun u => f u.1 u.2) :
    PTime e fun i => port (h i) := by
  let V := fun i => Fin (n i)
  let W := fun i => Wire (p i)
  let T := fun i => Option (Fin (p i))
  refine PTime.lam (.fin hn) (PTime.of_unique (p := fun u w => ∀ j,
    read w (test j) = f u.1 (test j) u.2)
    (.sum (.const F2) (.fin hp.weaken)) (PDec.all (.option (.fin hp.weaken.weaken)) ?_) ?_)
  · let β := Σ u : Σ a : Σ i, V i, W a.1, T u.1.1
    let base := ext (ext (ext e V) fun a => W a.1) fun u => T u.1.1
    have ph : PTime base (fun u : β => p u.1.1.1) := hp.weaken.weaken.weaken
    have v : PTime base (fun u : β => test u.2) := by unfold test; ptime
    have y := hf.pull (fun u : β => ⟨u.1.1.1,test u.2⟩) (PTree.self.fst.fst.fst.node v)
    have w : PTime base (fun u : β => u.1.2) := PTree.self.fst.snd
    have r : PTime base (fun u : β => u.1.1.2) := PTree.self.fst.fst.snd
    exact PDec.eq (show PTime base (fun u : β => read u.1.2 (test u.2)) by unfold read; ptime)
      (PTime.app _ _ y r)
  · intro u w
    exact ⟨fun a => separate _ _ fun j => (a j).trans (port_correct _ _ _).symm,
      by rintro rfl j; exact port_correct _ _ _⟩
end

end CompactFE.Topology.Local
