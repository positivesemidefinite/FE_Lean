module
public import FE.ReadCost
public import FE.Printers
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Join the item evaluator circuits and decode all labels. -/
noncomputable section
namespace CompactFE.Dynamic
open Complexity Cryptography Filter Topology Arrays Shared ThreeXors.Paper AnyInput
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {κ c₀ a₀ z u c b p g n k : ℕ} {O : Obf κ c₀ a₀}
variable {I X Y : Type} [Bits X] [Bits Y]

theorem read_job {run : I → X → Y} (J : Job κ c₀ run)
    (wire : Wired J) (small : HasCirc (Function.uncurry fun w => (O J.p w).eval) g) :
    HasCirc (Function.uncurry (J.print O).eval) g := by
  let a := Small.ordered (X := Small.Package J.p a₀) le_rfl
  have H := a.readWire.comp (show IsProj (fun x : Str (J.print O).width × X => x.1) from IsProj.id.fst)
  exact wire.2.comp_circ (small.comp_proj (H.fst.prodMk (H.snd.prodMk (wire.1.comp IsProj.id.snd))))

def nodes (f : Query n) := Fintype.card (GC.Nodes (n+2) f.1 f.2.1)

theorem read_message (f : Query n) (pad : PadFor f k) (hp : LocalCirc pad c) :
    HasCirc (fun y : Idx (Message f k) → F2 =>
      let z := (bitsEquiv (Message f k)).symm y
      AnyInput.decode f pad z.1 z.2)
      (GC.readPrice (nodes f) f.1 k c) := by
  have H : IsProj (bitsEquiv (Message f k)).symm := by
    intro i
    simp only [bit_bitsEquiv_symm]; exact Or.inl ⟨⟨i,()⟩,rfl⟩
  have L : IsProj (fun z : Message f k => attach z.2 z.1.2) := by
    refine IsProj.pi fun i => ?_
    unfold attach
    cases finSumFinEquiv.symm i <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> fun_prop
  have T := GC.read_cost pad (network f) hp
  rw [Fintype.card_fin] at T
  exact T.comp_proj (H.fst.fst.prodMk (L.comp H))

variable {run : I → Str p → Y} (E : Extension κ c₀ run)

theorem evaluate_items (wire : ∀ j, Wired (E.jobs j)) (read : IsProj E.read)
    (small : ∀ j, HasCirc (Function.uncurry fun w => (O (E.jobs j).p w).eval) g)
    (pad : LocalCirc (E.draw.indexed (Pke.Garble.Pads (longSeed E.d)
      (GC.Nodes (E.n+2) E.f.1 E.f.2.1)) E.j) c) :
    HasCirc (Function.uncurry (E.print O).eval)
      (GC.readPrice (nodes E.f) E.f.1 (longSeed E.d) c + E.count*g) := by
  let T := E.layout.Listing (E.items O)
  let A := Small.ordered (X := T) le_rfl
  let Z := Str (E.print O).width × Str p
  let H (z : Z) := A.read z.1
  have h : IsProj H := A.readWire.comp IsProj.id.fst
  have listing : HasCirc (fun z : Z => fun j => (E.items O j).eval (H z j) z.2) (E.count*g) := by
    refine HasCirc.pi_const fun j => ?_
    exact (read_job (E.jobs j) (wire j) (small j)).comp_proj
      (((IsProj.apply j).comp h).prodMk IsProj.id.snd)
  exact read.comp_circ ((read_message E.f _ pad).comp listing)

end CompactFE.Dynamic
