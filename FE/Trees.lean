module
public import FE.Scheme
public import Shared.Cryptography.Pseudorandom.Puncturing
@[expose] public section


/-! The two fillings used at the puncturing step of Lemma 4.2.
Only the literal at the missing point and the sibling keys are needed. -/
noncomputable section
namespace CompactFE
open Cryptography Complexity
open scoped Classical
variable {n a b k l S S' c : ℕ} {ε : ℝ} {Y T F : Type}

theorem image_bound (G : Str a → Str b) :
    (unif (Str b)).pr (fun t => t ∈ Set.range G) ≤ (2:ℝ)^a / 2^b := by
  have E : (fun t => t ∈ Set.range G) = (fun t => t ∈ Finset.univ.image G) := by
    funext t
    simp [Set.mem_range]
  rw [E, pr_unif_mem]
  have h : ((Finset.univ.image G).card : ℝ) ≤ Fintype.card (Str a) := by
    exact_mod_cast (Finset.card_image_le.trans (Finset.card_univ.le))
  have g := div_le_div_of_nonneg_right h (Nat.cast_nonneg (Fintype.card (Str b)) : (0:ℝ) ≤ _)
  simpa [Str,F2,ZMod.card] using g

theorem collisions (Q l : ℕ) :
    (unif (Fin Q → Str l)).pr (fun j => ¬Function.Injective j) ≤ (Q.choose 2:ℝ)/2^l := by
  simpa [Str,F2,ZMod.card] using pr_not_injective_le_choose (ι := Fin Q) (α := Str l)

abbrev Siblings (b k : ℕ) := PuncturedKey 1 b (Str k)
variable (G : Str k → Str k × Str k)
def leaf (expand : Str k → Y) (r : Str k) (t : Str b) := expand (ggm G r (List.ofFn t))
def cut (r : Str k) (t : Str b) := ggmPuncture G r (fun _ : Fin 1 => t)
def off (expand : Str k → Y) (p : Siblings b k) (u : Str b) := expand (ggmPunctured G p u)

theorem off_cut (expand : Str k → Y) (r : Str k) {t u : Str b} (ne : t ≠ u) :
    off G expand (cut G r t) u = leaf G expand r u := by
  exact congrArg expand (ggmPunctured_eq (G := G) (p := fun _ : Fin 1 => t)
    (by decide) r (fun _ => ne))

/-- The expanded value can be used repeatedly in a *single* test. -/
theorem hidden_leaf [Bits Y] [Finite Y] [Nonempty Y] (expand : Str k → Y)
    (hg : Pseudorandom (law G) S ε) (he : Pseudorandom (law expand) S ε)
    (cg : HasCirc G c) (ce : HasCirc expand c)
    (budget : S' + 1*c + (1*b + 1)*(b*c) ≤ S) (t : Str b) :
    PseudorandomGiven (law fun r => (cut G r t, fun _ : Fin 1 => leaf G expand r t))
      S' ((2 * (1*b + 1) * b + 1 : ℕ) * ε) :=
  ggmPuncturable_secure (t := 1) (l := b) (by decide) hg he cg ce budget
    (fun _ => t) fun _ _ _ => Subsingleton.elim _ _

variable (R : Str k → Bundle n k)
def cutSend (tag : Str a → Str b) (p : Siblings b k) (σ : Str a) : Rows n k :=
  if tag σ = p.1 0 then 0 else outer (off G R p (tag σ))

theorem send_eq (tag : Str a → Str b) (r : Str k) {t : Str b}
    (outside : t ∉ Set.range tag) :
    (fun σ => outer (leaf G R r (tag σ))) = cutSend G R tag (cut G r t) := by
  funext σ
  have h : tag σ ≠ t := fun ht => outside ⟨σ,ht⟩
  unfold cutSend
  rw [if_neg (show tag σ ≠ (cut G r t).1 0 from h), off_cut _ _ _ h.symm]

variable (P : Mask k l) (garble : F → Str k → Literal n k T)
def fullRead (f : F) (j : Str l) (r s : Str k) (u : Str b) : Literal n k T :=
  let g := leaf G (garble f) s u
  (g.1, wrap P j (leaf G R r u) g.2)

def cutRead (f : F) (j : Str l) (p q : Siblings b k) (w : Literal n k T)
    (u : Str b) : Literal n k T :=
  if u = p.1 0 then w else
    let g := off G (garble f) q u
    (g.1, wrap P j (off G R p u) g.2)

theorem read_eq (f : F) (j : Str l) (r s : Str k) (t : Str b) :
    fullRead G R P garble f j r s =
    cutRead G R P garble f j (cut G r t) (cut G s t) (fullRead G R P garble f j r s t) := by
  funext u
  unfold cutRead
  by_cases h : u = t
  · rw [if_pos (show u = (cut G r t).1 0 from h),h]
  · rw [if_neg (show u ≠ (cut G r t).1 0 from h),
      off_cut _ _ _ (Ne.symm h), off_cut _ _ _ (Ne.symm h)]
    rfl

theorem sender_change {Z : Type} [Bits Z] (tag : Str a → Str b) (r : Str k)
    (real punctured : Str b → Law Z) (ep : 0 ≤ ε)
    (obf : ∀ t, (fun σ => outer (leaf G R r (tag σ))) = cutSend G R tag (cut G r t) →
      Indist S ε (real t) (punctured t)) :
    Indist S (ε + (2:ℝ)^a / 2^b) ((unif _).bind real) ((unif _).bind punctured) :=
  (Indist.bind_bad (bad := fun t => t ∈ Set.range tag) (unif _) ep
    (fun t h => obf t (send_eq G R tag r h))).mono le_rfl (add_le_add le_rfl (image_bound tag))

end CompactFE
