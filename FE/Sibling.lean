module
public import FE.PunctureCost
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A circuit whose inputs include the punctured key as well as the
point. This makes the whole topology independent of the key values. -/
noncomputable section
namespace CompactFE
open Cryptography Complexity
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2600000
variable {p k c : ℕ} {G : Str k → Str k × Str k}

def before (i : Fin p) (x : Str p) : Str i.val := fun j => x (Fin.castLE i.isLt.le j)

theorem turn (x y : Str p) (i : Fin p) :
    sibling x i <+: List.ofFn y ↔ before i x = before i y ∧ x i + 1 = y i := by
  have he (v : Str p) : (List.ofFn v).take i.val = List.ofFn (before i v) := by
    apply List.ext_getElem
    · simp
    · intros; simp [before]
  rw [List.prefix_iff_eq_take,length_sibling,List.take_succ_eq_append_getElem (by simp),List.getElem_ofFn]
  rw [sibling,he,he]
  simp

theorem off_one (f : Fin 1 → Str p) (v : Fin 1 × Fin p) :
    OffPaths f (sibling (f v.1) v.2) := by
  intro i h
  have e := (turn _ _ _).mp h
  rw [Subsingleton.elim i v.1] at e
  exact colour_ne _ e.2

theorem turn_cost (i : Fin p) :
    HasCirc (fun z : Str p × Str p => if sibling z.1 i <+: List.ofFn z.2 then (1:F2) else 0)
      (2*p+2) := by
  have L : HasCirc (fun z : Str p × Str p => before i z.1) 0 :=
    IsProj.hasCirc (by unfold before; fun_prop)
  have R : HasCirc (fun z : Str p × Str p => before i z.2) 0 :=
    IsProj.hasCirc (by unfold before; fun_prop)
  have J : HasCirc (fun z : Str p × Str p => if z.1 i + 1 = z.2 i then (1:F2) else 0) 1 :=
    IsProj.op (fun x y => if x+1=y then 1 else 0) (by fun_prop) (by fun_prop)
  refine (((L.eqTest R).mul J).mono ?_).congr fun z => ?_
  · simp
  · simp only [turn]; split_ifs <;> simp_all

def siblingsWork (p k c : ℕ) := p*((2*p+2)+walk p k c+3*k)

theorem siblings_cost (hg : HasCirc G c) :
    HasCirc (fun z : Siblings p k × Str p => off G id z.1 z.2) (siblingsWork p k c) := by
  let X := Siblings p k × Str p
  let ok (v : Fin 1 × Fin p) (z : X) :=
    OffPaths z.1.1 (sibling (z.1.1 v.1) v.2) ∧ sibling (z.1.1 v.1) v.2 <+: List.ofFn z.2
  let next (v : Fin 1 × Fin p) (z : X) :=
    ggm G (z.1.2 v) ((List.ofFn z.2).drop (v.2 + 1))
  let go (s : List (Fin 1 × Fin p)) (z : X) :=
    (s.find? fun v => decide (ok v z)).elim (0 : Str k) (fun v => next v z)
  have chk (v : Fin 1 × Fin p) : HasCirc (fun x => if ok v x then (1:F2) else 0) (2*p+2) := by
    simp only [ok,off_one,true_and]
    exact (turn_cost v.2).comp_proj (show IsProj (fun x : X => (x.1.1 v.1,x.2)) by unfold X Siblings; fun_prop)
  have step (v : Fin 1 × Fin p) : HasCirc (next v) (walk p k c) := by
    have H := (hasCirc_ggm_drop (l := p) hg (v.2+1)).comp_proj
      (show IsProj (fun x : X => (x.1.2 v,x.2)) by unfold X Siblings; fun_prop)
    simpa only [next,walk,len_fun,Fintype.card_fin,len_F2,mul_one] using H
  have recCost (s : List (Fin 1 × Fin p)) :
      HasCirc (go s) (s.length*((2*p+2)+walk p k c+3*k)) := by
    induction s with
    | nil => exact (IsProj.const _).hasCirc
    | cons v s ih =>
      refine (((chk v).ite (step v) ih).mono ?_).congr fun x => ?_
      · rw [List.length_cons,Nat.succ_mul s.length]
        simp only [len_fun,Fintype.card_fin,len_F2,mul_one]; omega
      · by_cases h : ok v x <;> simp [go,List.find?,h]
  have K := recCost (allOf _)
  rw [length_allOf,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,one_mul] at K
  exact K

end CompactFE
