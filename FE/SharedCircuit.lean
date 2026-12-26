module
public import FE.ItemCompiler
public import FE.Sibling
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A shared topology for families of functions with real and
punctured fillings. Gate descriptions are independent of the filling. -/
noncomputable section
namespace CompactFE.Topology
open Dynamic Target Complexity Cryptography
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {p s t : ℕ} {I X Y M A B : Type} [Bits X] [Bits Y] [AddCommGroup Y] [LinearBits Y]

theorem shared {run : I → Str p → Y} {g : X → Y} (input : I → Str p → X)
    (wire : ∀ i, IsProj (input i)) (cost : HasCirc g s) (h : ∀ i x, g (input i x) = run i x) :
    ∃ F : Program run, IsProj F.read ∧ F.n = len X ∧ querySize F.f = s+len Y := by
  let e : Idx X ≃ Fin (len X) := Fintype.equivOfCardEq (by rw [card_idx,Fintype.card_fin])
  let b := Small.padding (X := Y) le_rfl
  obtain ⟨C,hC⟩ := hasCirc_iff_gates.mp (b.writeWire.comp_circ cost)
  let f : Query (len X) := ⟨len Y,s,C.rename e (fun j => ⟨j,()⟩)⟩
  let data (i : I) (x : Str p) (j : Fin (len X)) := bit (e.symm j) (input i x)
  have w (i) : IsProj (data i) := IsProj.pi fun j => (wire i).bit (e.symm j)
  have eq (i x) : f.2.run (data i x) = b.write (run i x) := by
    unfold f Netlist.run
    rw [Gates.run_rename]
    have he : (fun j => data i x (e j)) = bits (input i x) := by
      funext j; simp [data]; rfl
    rw [he,hC,h]
    rfl
  refine ⟨⟨len X,f,data,w,b.read,fun i x => ?_,fun i i' he x => ?_⟩,b.readWire,rfl,rfl⟩
  · rw [eq,b.left]
  · rw [eq,eq,he]

abbrev Inputs (M A B : Type) (p : ℕ) := F2 × M × A × B × Str p
def branchPrice (m a b p y s t : ℕ) := (1+m+a+b+p)+(s+t+3*y+y)

variable [Bits M] [Bits A] [Bits B] [Inhabited A] [Inhabited B]
theorem branches (run : M × (A ⊕ B) → Str p → Y)
    (real : HasCirc (fun z : M × A × Str p => run (z.1,.inl z.2.1) z.2.2) s)
    (punctured : HasCirc (fun z : M × B × Str p => run (z.1,.inr z.2.1) z.2.2) t) :
    ∃ F : Program run, IsProj F.read ∧ F.n + querySize F.f = branchPrice (len M) (len A) (len B) p (len Y) s t := by
  let fill : M × (A ⊕ B) → Str p → Inputs M A B p
    | (m,.inl a) => fun x => (1,m,a,default,x)
    | (m,.inr b) => fun x => (0,m,default,b,x)
  have wire (i) : IsProj (fill i) := by
    rcases i with ⟨m,a|b⟩ <;> simp only [fill] <;> fun_prop
  have H := (show HasCirc (fun z : Inputs M A B p => z.1) 0 from IsProj.id.fst.hasCirc).ite
    (real.comp_proj (show IsProj (fun z : Inputs M A B p => (z.2.1,z.2.2.1,z.2.2.2.2)) by unfold Inputs; fun_prop))
    (punctured.comp_proj (show IsProj (fun z : Inputs M A B p => (z.2.1,z.2.2.2.1,z.2.2.2.2)) by unfold Inputs; fun_prop))
  obtain ⟨F,w,hF,h⟩ := shared (run := run) fill wire H
    (by rintro ⟨m,a|b⟩ x <;> simp [fill])
  refine ⟨F,w,?_⟩
  rw [h,hF]
  simp only [Inputs,len_prod,len_fun,Fintype.card_fin,len_F2,mul_one,branchPrice]
  omega

end CompactFE.Topology
