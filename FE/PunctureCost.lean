module
public import FE.RowCost
public import FE.BinCalc
public import Shared.Complexity.PolyTime.Calculus.Coded
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Gate counts for fixed fillings of both types of GGM programs. The
punctured program includes the search for the first available sibling. -/
noncomputable section
namespace CompactFE
open Cryptography Complexity
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2600000
variable {p k c : ℕ} {G : Str k → Str k × Str k}

theorem prefix_cost (s : List F2) (hs : s.length ≤ p) :
    HasCirc (fun x : Str p => if s <+: List.ofFn x then (1:F2) else 0) p := by
  let f (x : Str p) : Str s.length := fun i => x (Fin.castLE hs i)
  have he (x : Str p) : (List.ofFn x).take s.length = List.ofFn (f x) := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hs]
    · intros; simp [f]
  have hw : IsProj f := by unfold f; fun_prop
  refine (((hasCirc_eq_const s.get).comp_proj hw).mono (by simpa using hs)).congr fun x => ?_
  have eq : s <+: List.ofFn x ↔ f x = s.get := by
    rw [List.prefix_iff_eq_take,he]
    exact ⟨fun h => List.ofFn_injective (h.symm.trans (List.ofFn_get s).symm),
      fun h => by rw [h,List.ofFn_get]⟩
  simp only [eq]

def walk (p k c : ℕ) := p*(c+3*k)
def searchPrice (p k c : ℕ) := p + walk p k c + 3*k

theorem leaf_cost (hg : HasCirc G c) (r : Str k) :
    HasCirc (leaf G id r : Str p → Str k) (walk p k c) := by
  have H := (hasCirc_ggm (l := p) hg).comp_proj ((IsProj.const r).prodMk IsProj.id)
  simpa only [leaf,id,walk,len_fun,Fintype.card_fin,len_F2,mul_one] using! H

theorem off_cost (hg : HasCirc G c) (z : Siblings p k) :
    HasCirc (off G id z) (p*searchPrice p k c) := by
  let ok (v : Fin 1 × Fin p) (x : Str p) :=
    OffPaths z.1 (sibling (z.1 v.1) v.2) ∧ sibling (z.1 v.1) v.2 <+: List.ofFn x
  let next (v : Fin 1 × Fin p) (x : Str p) :=
    ggm G (z.2 v) ((List.ofFn x).drop (v.2 + 1))
  let go (s : List (Fin 1 × Fin p)) (x : Str p) :=
    (s.find? fun v => decide (ok v x)).elim (0 : Str k) (fun v => next v x)
  have chk (v : Fin 1 × Fin p) : HasCirc (fun x => if ok v x then (1:F2) else 0) p := by
    by_cases h : OffPaths z.1 (sibling (z.1 v.1) v.2)
    · simp only [ok,h,true_and]
      exact prefix_cost _ (by rw [length_sibling]; omega)
    · simp only [ok,h,false_and,if_false]
      exact (IsProj.const _).hasCirc
  have step (v : Fin 1 × Fin p) : HasCirc (next v) (walk p k c) := by
    have H := (hasCirc_ggm_drop (l := p) hg (v.2+1)).comp_proj ((IsProj.const (z.2 v)).prodMk IsProj.id)
    simpa only [next,walk,len_fun,Fintype.card_fin,len_F2,mul_one] using H
  have recCost (s : List (Fin 1 × Fin p)) : HasCirc (go s) (s.length * searchPrice p k c) := by
    induction s with
    | nil => exact (IsProj.const _).hasCirc
    | cons v s ih =>
      refine (((chk v).ite (step v) ih).mono ?_).congr fun x => ?_
      · rw [List.length_cons,Nat.succ_mul s.length]
        simp only [searchPrice,len_fun,Fintype.card_fin,len_F2,mul_one]
        omega
      · by_cases h : ok v x <;> simp [go,List.find?,h]
  have K := recCost (allOf _)
  rw [length_allOf,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,one_mul] at K
  exact K

end CompactFE
