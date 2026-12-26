module
public import FE.Trees
@[expose] public section


/-! The identifier list can be sampled before the interaction. At distinct
identifiers the whole table of *unused* pads can therefore be replaced at
once, even if the functions and the stopping time depend on earlier answers. -/
noncomputable section
namespace CompactFE
open Cryptography Complexity
open scoped Classical
variable {Q n k l S S' c : ℕ} {ε δ : ℝ} {Y T : Type}

/-- Use the prefix-free theorem directly on the presampled identifiers. -/
theorem leaves (G : Str k → Str k × Str k) (expand : Str k → Y)
    [Bits Y] [Finite Y] [Nonempty Y]
    (hg : Pseudorandom (law G) S ε) (he : Pseudorandom (law expand) S' δ)
    (cg : HasCirc G c) (ce : HasCirc expand c)
    (budget : S' + Q*c + Q*(l*c) ≤ S)
    {j : Fin Q → Str l} (hj : Function.Injective j) :
    Pseudorandom (law fun r a => leaf G expand r (j a)) S' (Q*(l*ε) + Q*δ) := by
  let paths (a : Fin Q) := List.ofFn (j a)
  have tree := ggm_prefixFree (S' := S' + Q*c) (l := l) (p := paths) hg cg
    (by simp [paths]) (fun a b pre => hj (List.ofFn_injective
      (pre.eq_of_length (by simp [paths])))) (by simpa using budget)
  have out := Pseudorandom.pi (fun _ : Fin Q => he)
  rw [← law_pi_eq_pi] at out
  have circ : HasCirc (fun w : Fin Q → Str k => fun i => expand (w i)) (Q*c) := by
    simpa using (HasCirc.pi_const (f := fun w : Fin Q → Str k => fun i => expand (w i))
      fun i => ce.comp_proj (IsProj.apply i))
  have h := tree.map out circ le_rfl
  simpa only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using! h

abbrev Pads (n k Q : ℕ) := Fin n → Fin Q → Lbl k
def hidden (P : Mask k l) (j : Fin Q → Str l) (s : Fin n → Str k) : Pads n k Q :=
  fun i a => P (s i) (j a)

theorem hidden_pads (G : Str k → Str k × Str k) (expand : Str k → Lbl k)
    (hg : Pseudorandom (law G) S ε) (he : Pseudorandom (law expand) S' δ)
    (cg : HasCirc G c) (ce : HasCirc expand c) (budget : S' + Q*c + Q*(l*c) ≤ S)
    {j : Fin Q → Str l} (hj : Function.Injective j) :
    Pseudorandom (law (hidden (n := n) (leaf G expand) j)) S' (n*(Q*(l*ε) + Q*δ)) := by
  have h := Pseudorandom.pi (fun _ : Fin n => leaves G expand hg he cg ce budget hj)
  rw [← law_pi_eq_pi] at h
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using! h

/-- Transpose the table to give one fresh vector per issuance. -/
def transpose : Pads n k Q ≃ (Fin Q → Active n k) :=
  ⟨fun p a i => p i a, fun p i a => p a i, fun _ => rfl, fun _ => rfl⟩

theorem fresh (d : Fin Q → Active n k) :
    (law fun p : Pads n k Q => fun a i => d a i + p i a) = unif (Fin Q → Active n k) :=
  (law_equiv transpose (fun z => d + z)).trans (law_add_left d)

def visible (P : Mask k l) (j : Str l) (v : Active n k)
    (g : T × Active n k) (u : Active n k) : Literal n k T :=
  (g.1, joinRows v (fun i => g.2 i + P (v i).2 j) u)

/-- One online issuance. Integrating out a fresh hidden pad leaves a
literal computable just from the table and selected labels. -/
theorem erase_unused (P : Mask k l) (j : Str l) (v : Active n k)
    (x : Str n) (g : Literal n k T) :
    (law fun p : Active n k => (g.1, joinRows v
      (fun i => g.2 i (x i) + P (v i).2 j)
      (fun i => g.2 i (x i + 1) + p i))) =
      law (visible P j v (g.1, chooseRows g.2 x)) :=
  law_comp (law_add_left (fun i => g.2 i (x i + 1))) (visible P j v (g.1, chooseRows g.2 x))

/-- The bijection is valid jointly with all literals for arbitrary
tables. In particular the active seeds are *shared* across requests. -/
theorem split_law (P : Mask k l) (j : Fin Q → Str l) (x : Str n)
    (g : Fin Q → Literal n k T) :
    (law fun r : Bundle n k => (chooseRows (outer r) x, fun a =>
      ((g a).1, wrap P (j a) r (g a).2))) =
    law fun w : Active n k × (Fin n → Str k) => (w.1, fun a =>
      visible P (j a) w.1 ((g a).1, chooseRows (g a).2 x)
        (fun i => (g a).2 i (x i + 1) + hidden P j w.2 i a)) := by
  rw [← law_equiv (split x)]
  apply law_congr
  intro r
  exact Prod.ext rfl (funext fun a => Prod.ext rfl (split_rows r P (j a) x (g a).2))

end CompactFE
