module
public import FE.JointCompiler
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Evaluation gate count, adapted from the point-and-permute
evaluation argument in ThreeXors.Background.Garbling.CostOfGarbling.
Both the table and all the active labels are supplied on input wires. -/
noncomputable section
namespace CompactFE.GC
open Cryptography Complexity Pke.Garble
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {n k c : ℕ} {Γ O : Type} [Fintype Γ] [Fintype O]

def readPrice (g o k c : ℕ) :=
  g * (g * (4 * ((0 + ((1+k)*c+(1+k)*c+(1+k)) + (1+k)) + 2 + 2*(1+k)))) + o

theorem read_cost (pad : Str k → Pke.Garble.Pads k Γ) (N : Pke.Net (Fin n) (Fin n) Γ O)
    (hp : LocalCirc pad c) :
    HasCirc (Function.uncurry (decode pad N)) (readPrice (Fintype.card Γ) (Fintype.card O) k c) := by
  let Z := Garbled k Γ O × Active n k
  let W := Z × (Γ → Label k)
  let y (p : Z) := fun i => (p.2 i).1
  let act (p : Z) := fun i => pad (p.2 i).2
  let step (p : Z) (A : Γ → Label k) (g : Γ) :=
    p.1.1 (activeRow N (y p) A g) + activePad pad N (y p) (act p) A g
  have select (v : Fin n ⊕ Γ) : IsProj fun p : W => v.elim (y p.1) fun g => (p.2 g).1 := by
    rcases v with i | g <;> simp only [Sum.elim_inl,Sum.elim_inr,y] <;> unfold W Z <;> fun_prop
  have seed (v : Fin n ⊕ Γ) (q) :
      HasCirc (fun p : W => v.elim (act p.1 · q) fun g => pad (p.2 g).2 q) (len (Label k)*c) := by
    have H := ((IsProj.apply q).comp_local hp).hasCirc
    rcases v with i | g
    · exact H.comp_proj (show IsProj (fun p : W => (p.1.2 i).2) by unfold W Z; fun_prop)
    · exact H.comp_proj (show IsProj (fun p : W => (p.2 g).2) by unfold W Z; fun_prop)
  have row (g : Γ) (u : F2 × F2) : HasCirc (fun p : W => p.1.1.1 (g,u)) 0 :=
    IsProj.hasCirc (by unfold W Z; fun_prop)
  have round := HasCirc.pi_const (f := fun p : W => step p.1 p.2) fun g =>
    HasCirc.cases (((select (N.left g)).prodMk (select (N.right g))).hasCirc (s := 0))
      fun u => (row g u).add ((seed (N.left g) ((g,u),0)).add (seed (N.right g) ((g,u),1)))
  have labels := HasCirc.iterate (st := fun i p => (step p)^[i] 0) (n := Fintype.card Γ)
    ((IsProj.const 0).hasCirc (s := 0)) (fun _ _ => round) fun _ _ _ => Function.iterate_succ_apply' ..
  have out : IsProj fun (A : Γ → Label k) q => (A (N.out q)).1 := by fun_prop
  have h := (out.comp_circ labels).add ((show IsProj (fun p : Z => p.1.2) by unfold Z; fun_prop).hasCirc (s := 0))
  have two : Fintype.card F2 = 2 := ZMod.card _
  apply h.mono
  simp only [readPrice,Label,Pke.V,Pke.F2,Fintype.card_prod,two,len_fun,len_prod,len_F2,
    Fintype.card_fin,mul_one,zero_add,add_zero]
  norm_num

end CompactFE.GC
