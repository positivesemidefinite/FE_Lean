module
public import FE.Tower
public import FE.Iterate
public import Foundations.Program.Fold
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Extend the referee on point indicators linearly over ZMod q.
Each indicator is indexed by one list, one bit, and one team's blocks.
The circuit bound is polynomial in the number of these indicators. -/
noncomputable section
namespace CompactFE.Modular
open Pke LearningDnf LearningDnf.ManyKeys Finset Function
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {q K T f u t : ℕ} [NeZero q] {B : Type} [Fintype B]

abbrev Points (K f : ℕ) (B : Type) := Fin K × F2 × (B → V f)

def point (d : Points K f B) (p : V K) (y : B → V f) : ZMod q :=
  if d.2 = (p d.1,y) then 1 else 0

theorem interpolate (c : Points K f B → ZMod q) (p : V K) (y : B → V f) :
    ∑ d, c d * point d p y = ∑ i, c (i,p i,y) := by
  rw [Fintype.sum_prod_type]
  simp [point,mul_ite]

theorem Merge.linearize (M : Merge q (Fin K) F2 B (V f) (V u)) :
    ∃ W : Points K f B → (B → V f) → V u → ZMod q,
    ∀ p : V K, ∃ P : B → Points K f B → (B → V f) → ZMod q,
      (∀ j d, Ignores j (P j d)) ∧ ∀ d y,
        point d p y = W d y (M.digest y p) + ∑ j, P j d y := by
  choose W P hP e using fun d : Points K f B =>
    M.serves d.1 (fun a y => if d.2 = (a,y) then 1 else 0)
  exact ⟨W,fun p => ⟨fun j d => P d p j,fun j d => hP d p j,fun d y => e d p y⟩⟩

def price (q N : ℕ) := (N*q*q*(1+1)+1+1)^2 * (N*q+3)

theorem weighted {A X : Type} [Fintype A] [Bits X] (g : ZMod q → F2)
    (w : A → ZMod q) (f : X → A → Fin q → F2) (hf : IsProj f) :
    HasCirc (fun x => g (∑ a, residue (f x a) * w a)) (price q (Fintype.card A)) := by
  let J := A × Fin q
  let r : J → ZMod q := fun i => (i.2.val : ZMod q) * w i.1
  have h := HasProg.weightedSum univ r (b := fun (i : J) (z : J → F2) => z i)
    (fun i _ => (IsProj.apply i).isAffine.hasProg) g
  have hh : HasCirc (fun z : J → F2 => g (∑ i ∈ univ.filter (fun i => z i = 1), r i))
      (price q (Fintype.card A)) := by
    simpa [price,J,F2,ZMod.card] using h.hasCirc
  apply (hh.comp_proj (f := fun x (i : J) => f x i.1 i.2)
    (.pi fun i => (IsProj.apply _).comp ((IsProj.apply _).comp hf))).congr
  intro x
  simp only [residue,Finset.sum_filter,Fintype.sum_prod_type,sum_mul,ite_mul,zero_mul,J,r]

theorem count_points (hB : Fintype.card B = t) :
    Fintype.card (Points K f B) = K * (2 * 2^(f*t)) := by
  simp [Points,hB,pow_mul,F2,ZMod.card]

end CompactFE.Modular
