module
public import FE.Garbling
@[expose] public section


/-! Privacy of the table *jointly* with the input labels for the chosen
message. The observer sees the permutation colours of those labels. -/
noncomputable section
namespace CompactFE.GC
open Cryptography Complexity Pke.Garble
open scoped Classical
set_option synthInstance.maxSize 4096
variable {n k S B : ℕ} {ε : ℝ} {Γ O : Type} [Fintype Γ] [DecidableEq Γ] [Finite O]
variable (pad : Str k → Pke.Garble.Pads k Γ) (N : Pke.Net (Fin n) (Fin n) Γ O)
  (f : Str n → O → F2)

def view (x : Str n) (v : Active n k) (ω : Coins k Γ)
    (U : Fin n → Pke.Garble.Pads k Γ) :=
  garble pad N ω (fun i => (v i).1 + x i)
    fun i a => if a = (v i).1 then pad (v i).2 else U i

omit [DecidableEq Γ] in
theorem view_cost (x : Str n) (v : Active n k) (ω : Coins k Γ) :
    LocalCirc (view pad N x v ω) 2 := by
  let T := fun (U : Fin n → Pke.Garble.Pads k Γ) i a =>
    if a = (v i).1 then pad (v i).2 else U i
  have pick (w : Fin n ⊕ Γ) (a : F2) (j : Row Γ × F2) :
      LocalCirc (fun U => w.elim (fun i => T U i a j) (fun g => pad ((ω g).2 a) j)) 0 := by
    cases w with
    | inr g => exact (IsProj.const _).localCirc
    | inl i =>
      change LocalCirc (fun U => T U i a j) 0
      by_cases h : a = (v i).1
      · simp only [T,h,if_true]; exact (IsProj.const _).localCirc
      · simp only [T,if_neg h]; exact ((IsProj.apply j).comp (IsProj.apply i)).localCirc
  unfold view garble
  refine LocalCirc.prodMk (.pi fun ρ => ?_) (IsProj.const _).localCirc
  unfold row
  dsimp -failIfUnchanged only
  exact ((IsProj.const _).localCirc (s := 0) |>.add (pick _ _ _)).add (pick _ _ _)

omit [DecidableEq Γ] [Finite O] in
theorem view_uniform (x : Str n) (v : Active n k) (ω : Coins k Γ) :
    law (view pad N x v ω) =
      law (fun U : Fin n → F2 → Pke.Garble.Pads k Γ =>
        garble pad N ω (fun i => (v i).1 + x i)
          (fun i a => if a = (v i).1 then pad (v i).2 else U i a)) := by
  have hx : (law fun U : Fin n → F2 → Pke.Garble.Pads k Γ =>
      fun i => U i ((v i).1 + 1)) = unif _ := by
    rw [law_pi_eq_pi (fun i (u : F2 → Pke.Garble.Pads k Γ) => u ((v i).1 + 1)),unif_pi]
    exact congrArg Law.pi (funext fun i => law_apply (K := fun _ : F2 => Pke.Garble.Pads k Γ) _)
  rw [← law_comp hx]
  apply law_congr
  intro U
  apply congrArg (garble pad N ω (fun i => (v i).1 + x i))
  funext i a
  by_cases h : a = (v i).1
  · simp [h]
  · have eq : (v i).1 + 1 = a := Pke.F2.add_one_eq_of_ne h
    simp [eq]

omit [DecidableEq Γ] in
theorem inputs (x : Str n) (v : Active n k) (secure : Pseudorandom (law pad) B ε)
    (budget : S + (2*S+1)*2 ≤ B) :
    Indist S (n*ε)
      (law fun z : Coins k Γ × (Fin n → Str k) => view pad N x v z.1 (fun i => pad (z.2 i)))
      (law fun z : Coins k Γ × (Fin n → F2 → Pke.Garble.Pads k Γ) =>
        garble pad N z.1 (fun i => (v i).1 + x i)
          (fun i a => if a = (v i).1 then pad (v i).2 else z.2 i a)) := by
  have h := Pseudorandom.pi fun _ : Fin n => secure
  rw [← law_pi_eq_pi] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  apply Indist.law_prod
  intro ω
  rw [← view_uniform]
  exact Indist.map_local h (view_cost pad N x v ω) budget

theorem at_labels (h : N.Computes (fun x y => f (y+x))) (x : Str n) (v : Active n k)
    (secure : Pseudorandom (law pad) B ε) (budget : S + (2*S+1)*2 ≤ B) :
    Indist S (n*ε + Fintype.card Γ*ε)
      (law fun z : Coins k Γ × (Fin n → Str k) => view pad N x v z.1 (fun i => pad (z.2 i)))
      (law fun z : (Γ → Label k) × (Row Γ → Label k) =>
        simulate pad N (fun i => (v i).1) (fun i => pad (v i).2) z.1 z.2 (f x)) := by
  have hc : Pseudorandom (law pad) S ε := Indist.mono secure (by omega) le_rfl
  have he := inner pad N f h hc (fun i => (v i).1 + x i) (fun i => (v i).1) (fun i => pad (v i).2)
  have ex : (fun i => (v i).1) + (fun i => (v i).1 + x i) = x := by
    funext i
    change (v i).1 + ((v i).1 + x i) = x i
    rw [add_comm _ (x i), ← add_assoc,add_comm (v i).1 (x i),flip]
  rw [ex] at he
  exact (inputs pad N x v secure budget).trans he

theorem privacy (h : N.Computes (fun x y => f (y+x))) (x : Str n)
    (secure : Pseudorandom (law pad) B ε) (budget : S + (2*S+1)*2 ≤ B) :
    Indist S (n*ε + Fintype.card Γ*ε)
      (law fun ω => ((encode pad N ω).1,chooseRows (encode pad N ω).2 x))
      (law (fake pad N (f x))) := by
  let E : Randomness n k Γ ≃ Active n k × Coins k Γ × (Fin n → Str k) :=
    ((Equiv.prodCongr (split x) (Equiv.refl _)).trans (Equiv.prodAssoc ..)).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))
  rw [← law_equiv E.symm]
  apply Indist.law_prod
  intro v
  have ht := (at_labels pad N f h x v secure budget).map_proj
    (IsProj.id.prodMk (IsProj.const v))
  refine Indist.trans (ε := 0) (Indist.of_eq ?_) ht |>.mono le_rfl (zero_add _).le
  apply law_congr
  rintro ⟨ω,s⟩
  apply Prod.ext
  · apply congrArg (garble pad N ω (fun i => (v i).1 + x i))
    funext i a
    change pad (if a = (v i).1 then (v i).2 else s i) =
      if a = (v i).1 then pad (v i).2 else pad (s i)
    split_ifs <;> rfl
  · exact congrArg Prod.fst ((split x).apply_symm_apply (v,s))

end CompactFE.GC
