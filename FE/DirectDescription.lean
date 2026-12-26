module
public import FE.UniformDescription
public import FE.Factory
public import FE.LayoutEval
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A direct compiler. The description bound is common to all fillings,
even when the encoding lengths of the fillings differ. -/
noncomputable section
namespace CompactFE.Dynamic
open Complexity Cryptography Small Machine ThreeXors.Paper Construction
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2100000
variable {α : Type} {e : α → Complexity.Tree} {l : α → ℕ}
    {X Y : α → Type} [∀ i, Coded (X i)] [∀ i, Nonempty (X i)]
    [∀ i, Coded (Y i)] [∀ i, Bits (Y i)] [∀ i, Coded (Idx (Y i))]
    [∀ i, AddCommGroup (Y i)] [∀ i, LinearBits (Y i)]
    {κ c₀ : ℕ}

theorem direct_description (hl : PTime e l) (pos : ∀ i, 0 < l i)
    (sx : Bounded e X) (sy : PSpace e Y)
    {f : ∀ i, X i → Str (l i) → Y i}
    (hf : PTime (ext (ext e X) fun p => Str (l p.1)) (fun s => f s.1.1 s.1.2 s.2)) :
    ∃ (t : α → ℕ) (C : ∀ i, Compiler (l i) (t i) (f i)),
      PTime e t ∧ PTime (ext e X) (fun u => (C u.1).code u.2) ∧
      (∀ i, (C i).input = id) ∧
      PTime (ext e fun i => Str (t i)) (fun u => (C u.1).output u.2) ∧
      ∀ i, IsProj (C i).output := by
  obtain ⟨b,hb⟩ := uniform_description (e := ext e X) (l := fun u => l u.1)
    (Y := fun u => Y u.1) (f := fun u => f u.1 u.2) hl.weaken (fun u => pos u.1)
    (sy.pull Sigma.fst PTree.self.fst) hf
  have B : PBound (ext e X) (fun u => ((ext e X u).size+1)^b) :=
    (PBound.size.add (.const 1)).pow b
  obtain ⟨v,hv,hv'⟩ := B.exists_forall_le sx
  obtain ⟨t,ht,ht'⟩ := hv.exists_ptime
  obtain ⟨hy,d,hd,correct⟩ := hb (fun u => t u.1) ht.weaken
    (fun u => (hv' u).trans (ht' u.1))
  let a := fun i => ordered (X := Y i) (l := t i) (hy ⟨i,Classical.arbitrary (X i)⟩)
  let C : ∀ i, Compiler (l i) (t i) (f i) := fun i =>
    ⟨fun x => d ⟨i,x⟩,id,(a i).read,
      fun x r => (congrArg (a i).read (correct ⟨i,x⟩ r)).trans ((a i).left _),
      fun x y h => funext fun r => (correct ⟨i,x⟩ r).trans
        ((congrArg (a i).write (congrFun h r)).trans (correct ⟨i,y⟩ r).symm)⟩
  refine ⟨t,C,ht,hd,fun _ => rfl,?_,fun i => (a i).readWire⟩
  exact read_time (sy.pull Sigma.fst PTree.self.fst)
    (fun u => hy ⟨u.1,Classical.arbitrary (X u.1)⟩) PTime.var

end CompactFE.Dynamic
