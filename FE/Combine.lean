module
public import FE.Slices
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Assemble independent teams for the modular decoder. The digest is
one concatenated linear map, shared by every view. -/
noncomputable section
namespace CompactFE.Modular
open Pke LearningDnf LearningDnf.ManyKeys Finset Function
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 4200000
variable {q K T f u t l μ : ℕ} [NeZero q] {B : Type} [Fintype B]

def teamCost (q K f t : ℕ) := price q (K * (2 * 2^(f*t)))
def localCost (q K f t l : ℕ) :=
  Nat.clog 2 (q * (gates q (work q (teamCost q K f t) l) l + 1))

theorem combine (M : Merge q (Fin K) F2 B (V f) (V u)) (hB : Fintype.card B = t)
    (hT : T = (l+1)*t) (hμ : μ = (l+1)*u) :
    Nonempty (Teams K q T f μ t l (teamCost q K f t)) := by
  let E : Fin (l+1) × B ≃ Fin T := Fintype.equivOfCardEq (by simp [hB,hT])
  let D : Fin (l+1) × Fin u ≃ Fin μ := Fintype.equivOfCardEq (by simp [hμ])
  let b : Fin t ≃ B := Fintype.equivOfCardEq (by simp [hB])
  let d := fun (y : Blocks T f) => LinearMap.pi (fun a : Fin μ =>
    (LinearMap.proj (D.symm a).2) ∘ₗ M.digest (slice E (D.symm a).1 y))
  let row := fun (v : V μ) (i : Fin (l+1)) (j : Fin u) => v (D (i,j))
  have link (y p i) : row (d y p) i = M.digest (slice E i y) p := by
    funext j
    simp [row,d]
  let r := fun i : ℕ => (⟨min i l,by omega⟩ : Fin (l+1))
  have index (i : ℕ) (hi : i ≤ l) : (r i).val = i := min_eq_left hi
  choose R cost decomp using fun i => serve E i M
  refine ⟨{
    digest := d
    used := fun i => {a | (D.symm a).1.val ≤ i}
    grows := fun _ _ h => Nat.le_succ_of_le h
    block := fun i j => E (r i,b j)
    fresh := ?_
    read := fun i S y v => R (r i) S y (row v (r i))
    depends := ?_
    price := ?_
    decompose := ?_ }⟩
  · intro i hi j p a ha y y' eq
    change (D.symm a).1.val ≤ i at ha
    have same : slice E (D.symm a).1 y = slice E (D.symm a).1 y' := by
      funext k
      apply eq
      intro e
      have h := (Prod.mk.inj (E.injective e)).1
      rw [h,index (i+1) hi] at ha
      omega
    simp only [d,LinearMap.pi_apply,LinearMap.comp_apply,same]
  · intro i hi S y v v' hv
    refine congrArg (R (r i) S y) (funext fun j => hv _ ?_)
    change (D.symm (D (r i,j))).1.val ≤ i
    rw [D.symm_apply_apply]
    exact (index i hi).le
  · intro i _ y v g
    unfold teamCost
    rw [← count_points (K := K) (f := f) hB]
    exact cost _ _ _ _
  · intro i _ S p
    obtain ⟨w,blind,eq⟩ := decomp (r i) S p
    refine ⟨fun y j => w y (b j),fun j => blind _,fun y => ?_⟩
    rw [link,eq]
    exact (b.sum_comp (w y)).symm

theorem lookup [NeZero T] (e : q = 2^l)
    (M : Merge q (Fin K) F2 B (V f) (V u)) (hB : Fintype.card B = t)
    (hT : T = (l+1)*t) (hμ : μ = (l+1)*u) :
    Nonempty (Identity K q T f μ (q * terms q t l) (localCost q K f t l)) := by
  obtain ⟨A⟩ := combine M hB hT hμ
  exact A.decode e
end CompactFE.Modular
