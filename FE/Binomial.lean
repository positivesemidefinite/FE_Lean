module
public import FE.Modular
public import Mathlib.Data.Nat.Multiplicity
public import Mathlib.Data.Nat.Choose.Vandermonde
@[expose] public section


/-! Appendix U.3. Binomial coefficients in characteristic two on a
cyclic group of power-of-two order, including wraparound. -/
noncomputable section
namespace CompactFE.Modular
open Finset Pke
open scoped Classical
variable {q k : ℕ} [NeZero q]

def B (k : ℕ) (x : ZMod q) : F2 := (x.val.choose k : F2)

theorem periodic {l : ℕ} (a : ℕ) (hk : k < 2^l) :
    ((a + 2^l).choose k : F2) = a.choose k := by
  rw [Nat.add_choose_eq]
  push_cast
  rw [Finset.sum_eq_single (k,0)]
  · simp
  · intro j hj ne
    have e : j.1+j.2 = k := mem_antidiagonal.mp hj
    have hn : j.2 ≠ 0 := by
      intro h
      exact ne (Prod.ext (by simp [h] at e; exact e) h)
    have h := Nat.prime_two.dvd_choose_pow hn (show j.2 ≠ 2^l by omega)
    obtain ⟨m,hm⟩ := h
    rw [hm,Nat.cast_mul]
    have two : (↑(2:ℕ) : F2) = 0 := by decide
    rw [two,zero_mul,mul_zero]
  · simp

theorem addition {l : ℕ} (e : q = 2^l) (hk : k < q) (x y : ZMod q) :
    B k (x+y) = ∑ j ∈ antidiagonal k, B j.1 x * B j.2 y := by
  have hv : B k (x+y) = ((x.val+y.val).choose k : F2) := by
    unfold B
    rcases lt_or_ge (x.val+y.val) q with h|h
    · rw [ZMod.val_add_of_lt h]
    · rw [ZMod.val_add_val_of_le h]
      subst q
      exact (periodic _ hk).symm
  rw [hv,Nat.add_choose_eq]
  simp [B]

def expand (c : Fin q → F2) (x : ZMod q) : F2 := ∑ i, c i * B i.val x

theorem basis (f : ZMod q → F2) : ∃ c : Fin q → F2, ∀ x, f x = expand c x := by
  have h : Function.Bijective (expand (q := q)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp [ZMod.card]⟩
    intro a b hab
    funext j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      let x : ZMod q := j.val
      have hx : x.val = j.val := ZMod.val_natCast_of_lt j.isLt
      have e := congrFun hab x
      unfold expand at e
      rw [← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ (fun i => b i * B i.val x) (mem_univ j)] at e
      have tail : ∑ i ∈ univ.erase j, a i * B i.val x = ∑ i ∈ univ.erase j, b i * B i.val x := by
        apply Finset.sum_congr rfl
        intro i hi
        rcases lt_or_gt_of_ne (mem_erase.mp hi).1 with h|h
        · rw [ih i h]
        · simp [B,hx,Nat.choose_eq_zero_of_lt (show j.val < i.val from h)]
      rw [tail] at e
      simpa [B,hx] using add_right_cancel e
  obtain ⟨c,hc⟩ := h.surjective f
  exact ⟨c,fun x => (congrFun hc x).symm⟩

def low (k : ℕ) (x y : ZMod q) :=
  ∑ j ∈ (antidiagonal k).filter (fun j => j.1 ≤ k/2), B j.1 x * B j.2 y
def high (k : ℕ) (x y : ZMod q) :=
  ∑ j ∈ (antidiagonal k).filter (fun j => ¬ j.1 ≤ k/2), B j.1 x * B j.2 y

theorem halves {l : ℕ} (e : q = 2^l) (hk : k < q) (x y : ZMod q) :
    low k x y + high k x y = B k (x+y) := by
  rw [addition e hk]
  exact sum_filter_add_sum_filter_not _ _ _

def liftBit (σ : F2) : ZMod q := if σ = 1 then 1 else 0

/-- U.7 has no factor depending on σ in front of the first term. -/
theorem round {l : ℕ} (e : q = 2^l) (hk : k < q) (σ : F2) (η z β : ZMod q)
    (link : β = liftBit σ * η - z) :
    σ * B k η = low k (η-β) β + (1-σ)*low k (η+z) (-z) + σ*high k z (η-z) := by
  subst β
  rcases F2.eq_zero_or_one σ with rfl | rfl
  · simp [liftBit,CharTwo.add_self_eq_zero]
  · simpa [liftBit] using (halves e hk z (η-z)).symm

end CompactFE.Modular
