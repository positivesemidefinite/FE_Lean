module
public import FE.Teams
@[expose] public section


/-! Local circuit cost of computing a new coefficient. We enumerate
two residues and one bit here. The cost does not depend on the number
of possible digest values. -/
noncomputable section
namespace CompactFE.Modular
open Pke LearningDnf LearningDnf.ManyKeys Finset
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {q K T f μ t l s i w : ℕ} [NeZero q]

def work (q s : ℕ) : ℕ → ℕ
  | 0 => s
  | i+1 =>
    let w := work q s i
    q*q*(w+1+s+1+(s+(2*s+1)*(w+1))+1+1)

theorem mask_circuit (σ : Ref K q T f μ) (v : V μ)
    (small : ∀ y v, HasCirc (fun S => σ S y v) w) :
    LocalCirc (mask σ v) (w+1) := by
  refine .pi fun a => .pi fun b => .pi fun y => .pi fun j => ?_
  exact ((small y v).mul (show HasCirc (fun S : View K q T f => S a b y j) 0 from
    IsProj.hasCirc (by fun_prop))).localCirc

namespace Teams
variable (A : Teams K q T f μ t l s)
structure Ready (i : ℕ) (σ : Ref K q T f μ) : Prop where
  depends : ∀ S y, DependsOn (σ S y) (A.used i)
  price : ∀ y v, HasCirc (fun S => σ S y v) (work q s i)

theorem extend_used (i : ℕ) : A.used 0 ⊆ A.used i := by
  induction i with
  | zero => exact Set.Subset.rfl
  | succ i ih => exact ih.trans (A.grows i)

theorem start (g : ZMod q → F2) :
    A.Ready 0 fun S y v => g (A.read 0 S y v) :=
  ⟨fun S y _ _ e => congrArg g (A.depends 0 (Nat.zero_le _) S y e),
    fun y v => A.price _ (Nat.zero_le _) y v g⟩

theorem advance {σ : Ref K q T f μ} (hi : i+1 ≤ l) (h : A.Ready i σ)
    (g : F2 → ZMod q → F2) :
    A.Ready (i+1) fun S y v => g (σ S y v) (A.z i σ S y v) := by
  constructor
  · intro S y v v' hv
    have old (y') : σ S y' v = σ S y' v' :=
      h.depends S y' fun b hb => hv b (A.grows i hb)
    have me : mask σ v S = mask σ v' S := by
      funext a b y' j
      simp only [mask,old]
    have first : A.read 0 S y v = A.read 0 S y v' :=
      A.depends _ (Nat.zero_le _) _ _ fun b hb => hv b (A.extend_used _ hb)
    simp only [z,me,old,first]
    rw [A.depends (i+1) hi (mask σ v' S) y hv]
  intro y v
  let δ : ZMod q → ZMod q → F2 := fun a b => if b = a then 1 else 0
  let op := fun (r : ZMod q × ZMod q) (b : F2) => g b (r.2 - liftBit b*r.1)
  have terms (r : ZMod q × ZMod q) :=
    (((h.price y v).op (fun b _ => op r b) ((IsProj.const (0 : F2)).hasCirc (s := 0))).mul
      (A.price 0 (Nat.zero_le _) y v (δ r.1))).mul
        ((A.price (i+1) hi y v (δ r.2)).comp_local (mask_circuit σ v h.price))
  have c := HasCirc.sum univ fun r _ => terms r
  rw [card_univ,Fintype.card_prod,ZMod.card] at c
  simp only [add_zero, show len F2 = 1 by simp] at c
  rw [work]
  apply c.congr
  intro S
  simp [δ,Fintype.sum_prod_type,op,z,mul_ite]

end Teams
end CompactFE.Modular
