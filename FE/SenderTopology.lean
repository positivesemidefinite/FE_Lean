module
public import FE.FilledTopology
public import FE.SourcePrinting
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Generating the public seed topology with a common gate list for
both the master-seed and sibling fillings. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs AnyInput Topology
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2300000
variable {κ c₀ u : ℕ} {sel : Bool} (D : Construction κ c₀ u sel)
variable {α : Type} {e : α → Complexity.Tree} {p : α → Index}

abbrev PublicWires (u : ℕ) (sel : Bool) (i : Index) :=
  Inputs (MatrixBits (shortDim u i)) (Str (k u sel i)) (Branches u sel i) (a u i)

def fillPublic (u : ℕ) (sel : Bool) (i : Index) : PublicData u sel i → Str (a u i) → PublicWires u sel i
  | (m,.inl r) => fun z => (1,packMatrix _ m,r,0,z)
  | (m,.inr g) => fun z => (0,packMatrix _ m,0,g,z)

def runPublic (i : Index) (v : PublicWires u sel i) : Lbl (k u sel i) :=
  let m := unpackMatrix _ v.2.1
  let z := v.2.2.2.2
  if v.1 = 1 then (D.core i).seed (m,.inl v.2.2.1) z
  else (D.core i).seed (m,.inr v.2.2.2.1) z

theorem public_eval_time (h : D.Samplers) (hp : PTime e p)
    {v : ∀ i, PublicWires u sel (p i)} (hv : PTime e v) :
    PTime e fun i => D.runPublic (p i) (v i) := by
  obtain ⟨S,L⟩ := dims hp u sel
  have K := Machine.long L
  have B := (PTime.const 2).mulNat (Machine.short S)
  have T := draw_tag (D := fun i => D.short (p i)) S (fun i => sp u _) (fun i => h.short _)
    ((unpack_time S hv.snd.fst).pair hv.snd.snd.snd.snd)
  have A := path_time (D := fun i => D.long (p i)) L (fun i => lp u sel _) (fun i => h.long _)
    hv.snd.snd.fst B T
  have G := doubles (D := fun i => D.long (p i)) L (fun i => lp u sel _) (fun i => h.long _)
  have R := punctured_time K G B hv.snd.snd.snd.fst T
  have zero : PTime e fun i => (0 : Lbl (k u sel (p i))) := by
    exact (PTime.const (0 : F2)).pair (PTime.lam (.fin K) (.const 0))
  exact PTime.ite (PDec.eq hv.fst (.const 1)) ((PTime.const (1 : F2)).pair A)
    (PTime.ite (PDec.eq T (PTime.app _ _ hv.snd.snd.snd.fst.fst (.const 0))) zero
      ((PTime.const (1 : F2)).pair R))

theorem sender_topology (h : D.Samplers) (hp : PTime e p) :
    Generates e (fun i => (D.core (p i)).seed) (fun i => fillPublic u sel (p i)) := by
  obtain ⟨S,L⟩ := dims hp u sel
  have M : PSpace e fun i => MatrixBits (shortDim u (p i)) :=
    .arrow (.fin (Machine.count S)) (.arrow (.fin S) (.cube (Machine.bits S)))
  have K := PSpace.cube (Machine.long L)
  have X : PSpace e fun i => PublicWires u sel (p i) :=
    .prod (.const F2) (.prod M (.prod K (.prod (branch_space hp u sel) (.cube (Machine.short S)))))
  refine filled_topology X (.prod (.const F2) K) _ ?_ (fun i => D.runPublic (p i))
    (D.public_eval_time h hp.weaken PTime.var) ?_
  · rintro i ⟨m,r|g⟩ <;> simp only [fillPublic] <;> fun_prop
  · rintro i ⟨m,r|g⟩ z <;> simp [fillPublic,runPublic]

end CompactFE.Dynamic.Construction
