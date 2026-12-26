module
public import FE.UniformPrograms
public import FE.DirectJobTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Generating the filling of the outer topology from either form of
the input. Every inactive port is set to zero. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs AnyInput Topology
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2300000
variable {κ c₀ u : ℕ} {sel : Bool} (D : Construction κ c₀ u sel)
variable {α : Type} {e : α → Complexity.Tree} {p : α → Index}

theorem space_zero {X : α → Type} [∀ i, Coded (X i)] [∀ i, Bits (X i)]
    [∀ i, Coded (Idx (X i))] [∀ i, AddCommGroup (X i)] [∀ i, LinearBits (X i)]
    (h : PSpace e X) : PTime e (fun i => (0 : X i)) := by
  have t : PTime e (fun i => fun _ : Idx (X i) => (0:F2)) := .lam h.idx (.const 0)
  exact (PTime.bitsEquiv_symm h t).congr fun i => by
    apply (bitsEquiv (X i)).injective
    simp; rfl

theorem fill_public_time (hp : PTime e p)
    {r : ∀ i, PublicData u sel (p i)} (hr : PTime e r) {z : ∀ i, Str (a u (p i))} (hz : PTime e z) :
    PTime e (fun i => fillPublic u sel (p i) (r i) (z i)) := by
  obtain ⟨S,L⟩ := dims hp u sel
  have K := space_zero (PSpace.cube (Machine.long L))
  have B := space_zero (branch_space hp u sel)
  have m : PTime e fun i => packMatrix (shortDim u (p i)) (r i).1 := by
    unfold packMatrix
    ptime
  refine PTime.sumCases (δ := fun i _ => PublicWires u sel (p i))
    (f := fun i s => fillPublic u sel (p i) ((r i).1,s) (z i)) hr.snd ?_ ?_
  · exact (PTime.const (1:F2)).pair
      (m.weaken.pair (PTime.var.pair (B.weaken.pair hz.weaken)))
  · exact (PTime.const (0:F2)).pair
      (m.weaken.pair (K.weaken.pair (PTime.var.pair hz.weaken)))

theorem fill_secret_time (hp : PTime e p) {f : ∀ i, Query (p i).2} (hf : PTime e f)
    {r : ∀ i, SecretData u sel (p i) (f i)} (hr : PTime e r)
    {z : ∀ i, Str (b u (p i))} (hz : PTime e z) :
    PTime e (fun i => fillSecret u sel (p i) (f i) (r i) (z i)) := by
  have K := PSpace.cube (Machine.long (dims hp u sel).2)
  have B := branch_space hp u sel
  have R := space_zero (B.prod (B.prod (body_space hp hf u sel)))
  have S := space_zero (K.prod K)
  refine PTime.sumCases (δ := fun i _ => SecretWires u sel (p i) (f i))
    (f := fun i s => fillSecret u sel (p i) (f i) ((r i).1,s) (z i)) hr.snd ?_ ?_
  · exact (PTime.const (1:F2)).pair
      (hr.fst.weaken.pair (PTime.var.pair (R.weaken.pair hz.weaken)))
  · exact (PTime.const (0:F2)).pair
      (hr.fst.weaken.pair (S.weaken.pair (PTime.var.pair hz.weaken)))

theorem run_public_time (h : D.Samplers) (hp : PTime e p)
    {r : ∀ i, PublicData u sel (p i)} (hr : PTime e r) {z : ∀ i, Str (a u (p i))} (hz : PTime e z) :
    PTime e fun i => (D.core (p i)).seed (r i) (z i) :=
  (D.public_eval_time h hp (fill_public_time hp hr hz)).congr fun i => by
    rcases H : r i with ⟨m,s|b⟩ <;> simp [fillPublic,runPublic] <;> rfl

theorem run_secret_time (h : D.Samplers) (hp : PTime e p) {f : ∀ i, Query (p i).2} (hf : PTime e f)
    {r : ∀ i, SecretData u sel (p i) (f i)} (hr : PTime e r) {z : ∀ i, Str (b u (p i))} (hz : PTime e z) :
    PTime e fun i => (D.core (p i)).reader (f i) (r i) (z i) :=
  (D.secret_eval_time h hp hf (fill_secret_time hp hf hr hz)).congr fun i => by
    rcases H : r i with ⟨m,s|b⟩ <;> simp [fillSecret,runSecret] <;> rfl

end CompactFE.Dynamic.Construction
