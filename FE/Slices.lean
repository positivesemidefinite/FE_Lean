module
public import FE.Linearize
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A merge uses just one team. Blocks in every other team are passed
as parameters to the input table. -/
noncomputable section
namespace CompactFE.Modular
open Pke LearningDnf LearningDnf.ManyKeys Finset Function
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {q K T f u t l : ℕ} [NeZero q] {B : Type} [Fintype B]
variable (E : Fin (l+1) × B ≃ Fin T) (i : Fin (l+1))

def slice (y : Blocks T f) : B → V f := fun j => y (E (i,j))
def replace (y : Blocks T f) (z : B → V f) : Blocks T f :=
  fun a => if (E.symm a).1 = i then z (E.symm a).2 else y a

theorem restore (y : Blocks T f) : replace E i y (slice E i y) = y := by
  funext a
  obtain ⟨⟨j,b⟩,rfl⟩ := E.surjective a
  by_cases eq : j = i <;> simp [replace,slice,eq]

theorem replace_hides (b : B) (z : B → V f) :
    Ignores (E (i,b)) (fun y : Blocks T f => replace E i y z) := by
  intro y y' h
  funext a
  by_cases eq : a = E (i,b)
  · subst a; simp [replace]
  · simp [replace,h a eq]

theorem slice_hides {α : Type} {g : (B → V f) → α} {b : B} (h : Ignores b g) :
    Ignores (E (i,b)) (fun y => g (slice E i y)) := by
  intro y y' eq
  apply h
  intro j hj
  exact eq _ fun e => hj (Prod.mk.inj (E.injective e)).2

theorem serve (M : Merge q (Fin K) F2 B (V f) (V u)) :
    ∃ R : View K q T f → Blocks T f → V u → ZMod q,
    (∀ y v (g : ZMod q → F2), HasCirc (fun S => g (R S y v)) (price q (Fintype.card (Points K f B)))) ∧
    ∀ S p, ∃ w : Blocks T f → B → ZMod q,
      (∀ j, Ignores (E (i,j)) fun y => w y j) ∧
      ∀ y, total S p y - R S y (M.digest (slice E i y) p) = ∑ j, w y j := by
  obtain ⟨W,hW⟩ := M.linearize
  let data := fun (y : Blocks T f) (S : View K q T f) (d : Points K f B) =>
    S d.1 d.2.1 (replace E i y d.2.2)
  let c := fun S y d => residue (data y S d)
  let R := fun S y v => ∑ d, c S y d * W d (slice E i y) v
  refine ⟨R,fun y v g => weighted g (fun d => W d (slice E i y) v) (data y) ?_,fun S p => ?_⟩
  · unfold data; fun_prop
  obtain ⟨P,hP,eq⟩ := hW p
  refine ⟨fun y j => ∑ d, c S y d * P j d (slice E i y),fun j => ?_,fun y => ?_⟩
  · intro y y' e
    apply sum_congr rfl
    intro d _
    have same : c S y d = c S y' d := by
      unfold c data
      exact congrArg (fun z => residue (S d.1 d.2.1 z)) (replace_hides E i j d.2.2 e)
    exact congrArg₂ (· * ·) same (slice_hides E i (hP j d) e)
  have link : (∑ d, c S y d * point d p (slice E i y)) = total S p y := by
    rw [interpolate]
    simp only [c,data,total,restore]
  rw [← link]
  simp only [eq,mul_add,mul_sum,sum_add_distrib,R]
  rw [add_sub_cancel_left,sum_comm]

end CompactFE.Modular
