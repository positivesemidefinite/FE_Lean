module
public import FE.Referee
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Composition of one-list modular lookups, using the grouping and
padding maps of LearningDnf.Identity.Merge. The remainder is a sum
over blocks in the residue ring. -/
noncomputable section
namespace CompactFE.Modular
open Pke LearningDnf Finset Function
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
structure Merge (q : ℕ) (A X B Y D : Type) [Fintype B] [AddCommGroup X] [Module F2 X]
    [AddCommGroup D] [Module F2 D] where
  digest : (B → Y) → (A → X) →ₗ[F2] D
  serves : ∀ (c : A) (S : X → (B → Y) → ZMod q), ∃ W : (B → Y) → D → ZMod q,
    ∀ x, ∃ P : B → (B → Y) → ZMod q, (∀ b, Ignores b (P b)) ∧
      ∀ y, S (x c) y = W y (digest y x) + ∑ b, P b y

namespace Merge
variable {q : ℕ} {A A' X X' B B' Y D D' : Type} [Fintype B] [Fintype B']
  [AddCommGroup X] [Module F2 X] [AddCommGroup X'] [Module F2 X']
  [AddCommGroup D] [Module F2 D] [AddCommGroup D'] [Module F2 D']

def single : Merge q Unit X B Y X where
  digest _ := .proj ()
  serves _ S := ⟨fun y x => S x y,fun x => ⟨0,fun _ _ _ _ => rfl,by simp⟩⟩

def pad (M : Merge q A X B Y D) (embed : (A' → X') →ₗ[F2] A → X)
    (recover : ∀ c', ∃ (c : A) (g : X → X'), ∀ x, g (embed x c) = x c')
    (pack : D →ₗ[F2] D') (unpack : D' → D) (inverse : ∀ d, unpack (pack d) = d) :
    Merge q A' X' B Y D' where
  digest y := pack ∘ₗ M.digest y ∘ₗ embed
  serves c' S := by
    obtain ⟨c,g,hg⟩ := recover c'
    obtain ⟨W,hW⟩ := M.serves c fun z => S (g z)
    exact ⟨fun y d => W y (unpack d), fun x => by simpa only [LinearMap.comp_apply,hg,inverse] using hW (embed x)⟩

def comp (M : Merge q A X B Y D) (M' : Merge q A' D B' Y D') :
    Merge q (A' × A) X (B ⊕ B') Y D' := by
  let left (y : B ⊕ B' → Y) : B → Y := fun j => y (.inl j)
  let right (y : B ⊕ B' → Y) : B' → Y := fun j => y (.inr j)
  have whole (y) : Sum.elim (left y) (right y) = y := Sum.elim_comp_inl_inr y
  let group (g : A') : (A' × A → X) →ₗ[F2] A → X := .funLeft F2 X (g, ·)
  let digests (u : B → Y) : (A' × A → X) →ₗ[F2] A' → D := .pi fun g => M.digest u ∘ₗ group g
  refine ⟨fun y => M'.digest (right y) ∘ₗ digests (left y),?_⟩
  rintro ⟨g,c⟩ S
  choose W P hP eP using fun v : B' → Y => M.serves c (fun x u => S x (Sum.elim u v))
  choose V Q hQ eQ using fun u : B → Y => M'.serves g (fun d v => W v u d)
  refine ⟨fun y => V (left y) (right y),fun x => ?_⟩
  let a := fun b (y : B ⊕ B' → Y) => P (right y) (group g x) b (left y)
  let b := fun b (y : B ⊕ B' → Y) => Q (left y) (digests (left y) x) b (right y)
  refine ⟨Sum.elim a b,?_,fun y => ?_⟩
  · rintro (k|k) y y' h
    · have eq : right y = right y' := funext fun j => h (.inr j) (by simp)
      change P (right y) _ _ _ = P (right y') _ _ _
      rw [eq]
      exact hP _ _ _ fun j hj => h (.inl j) (by simpa using hj)
    · have eq : left y = left y' := funext fun j => h (.inl j) (by simp)
      change Q (left y) _ _ _ = Q (left y') _ _ _
      simp only [eq]
      exact hQ _ _ _ fun j hj => h (.inr j) (by simpa using hj)
  have E := eP (right y) (group g x) (left y)
  rw [whole] at E
  have H := eQ (left y) (digests (left y) x) (right y)
  change W _ _ (M.digest (left y) (group g x)) = _ at H
  rw [H] at E
  rw [Fintype.sum_sum_type]
  exact E.trans ((add_assoc ..).trans (congrArg (_ + ·) (add_comm ..)))

end Merge
end CompactFE.Modular
