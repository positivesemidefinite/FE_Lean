module
public import FE.Cylinder
@[expose] public section


/-! The modular linear-digest statement (U.5), with disjoint teams.
Each team's referee reads only its own and earlier digest positions.
All applications to masked tables keep earlier digests as formal
parameters until after the blind functions have been chosen. -/
noncomputable section
namespace CompactFE.Modular
open Pke LearningDnf LearningDnf.ManyKeys Finset
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {q K T f μ t l s i : ℕ} [NeZero q]

abbrev Ref (K q T f μ : ℕ) := View K q T f → Blocks T f → V μ → F2

def total (S : View K q T f) (p : V K) (y : Blocks T f) :=
  ∑ j, residue (S j (p j) y)

structure Teams (K q T f μ t l s : ℕ) [NeZero q] where
  digest : Blocks T f → V K →ₗ[F2] V μ
  used : ℕ → Set (Fin μ)
  grows : ∀ i, used i ⊆ used (i+1)
  block : ℕ → Fin t → Fin T
  fresh : ∀ i, i+1 ≤ l → ∀ j p b, b ∈ used i →
    Ignores (block (i+1) j) fun y => digest y p b
  read : ℕ → View K q T f → Blocks T f → V μ → ZMod q
  depends : ∀ i ≤ l, ∀ S y, DependsOn (read i S y) (used i)
  price : ∀ i ≤ l, ∀ y v (g : ZMod q → F2), HasCirc (fun S => g (read i S y v)) s
  decompose : ∀ i ≤ l, ∀ S p, ∃ w : Blocks T f → Fin t → ZMod q,
    (∀ j, Ignores (block i j) fun y => w y j) ∧
    ∀ y, total S p y - read i S y (digest y p) = ∑ j, w y j

def mask (σ : Ref K q T f μ) (v : V μ) (S : View K q T f) : View K q T f :=
  fun a b y j => σ S y v * S a b y j

theorem mask_total (σ : Ref K q T f μ) (v : V μ) (S : View K q T f) (p : V K) (y : Blocks T f) :
    total (mask σ v S) p y = liftBit (σ S y v) * total S p y := by
  rcases F2.eq_zero_or_one (σ S y v) with h|h <;> simp [total,mask,h,liftBit,residue]

namespace Teams
variable (A : Teams K q T f μ t l s)
def η (S : View K q T f) (p : V K) (y : Blocks T f) :=
  total S p y - A.read 0 S y (A.digest y p)
def z (i : ℕ) (σ : Ref K q T f μ) (S : View K q T f) (y : Blocks T f) (v : V μ) :=
  A.read (i+1) (mask σ v S) y v - liftBit (σ S y v) * A.read 0 S y v
def β (i : ℕ) (σ : Ref K q T f μ) (S : View K q T f) (p : V K) (y : Blocks T f) :=
  liftBit (σ S y (A.digest y p)) * A.η S p y - A.z i σ S y (A.digest y p)

theorem blind (S : View K q T f) (p : V K) : BlindSum t (A.η S p) := by
  obtain ⟨w,hw,eq⟩ := A.decompose 0 (Nat.zero_le _) S p
  exact ⟨w,fun j => ⟨_,hw j⟩,eq⟩

theorem next_blind (hi : i+1 ≤ l) (σ : Ref K q T f μ)
    (visible : ∀ S y, DependsOn (σ S y) (A.used i)) (S : View K q T f) (p : V K) :
    BlindSum t (A.β i σ S p) := by
  let old := fun (y : Blocks T f) (b : Fin μ) =>
    if b ∈ A.used i then A.digest y p b else 0
  have same (y) (b) (hb : b ∈ A.used i) : old y b = A.digest y p b := if_pos hb
  have omits (j) : Ignores (A.block (i+1) j) old := by
    intro y y' e
    funext b
    by_cases h : b ∈ A.used i
    · rw [same _ _ h,same _ _ h]
      exact A.fresh i hi j p b h e
    · simp [old,h]
  choose w hw eq using fun v => A.decompose (i+1) hi (mask σ v S) p
  refine ⟨fun y => w (old y) y,fun j => ⟨A.block (i+1) j,?_⟩,?_⟩
  · intro y y' e
    change w (old y) y j = w (old y') y' j
    rw [omits j e]
    exact hw _ j e
  intro y
  have meq : mask σ (old y) S = mask σ (A.digest y p) S := by
    funext a b y' j
    unfold mask
    rw [visible S y' (same y)]
  rw [← eq (old y) y,meq,mask_total]
  unfold β η z
  ring

end Teams
end CompactFE.Modular
