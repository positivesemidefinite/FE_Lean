module
public import FE.Retire
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Lemma U.2. Lift by one precision bit at a time. At each step we
reserve a set of indices before applying the binary theorem. Hence the
integer quotient is independent of every offset outside the new set. -/
noncomputable section
namespace Pke.NormalForm.Retire
open Finset
open scoped Classical
set_option maxHeartbeats 3200000
variable {I J K L L' : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K] [Fintype L]
    {B : (I → F2) →ₗ[F2] (K × J → F2) →ₗ[F2] (L → F2)}
    {B' : (J → F2) →ₗ[F2] (I ⊕ L → F2) →ₗ[F2] (L' → F2)}
    {g n l q : ℕ}

theorem precision (hg : 2 ≤ g) (hn : 1 ≤ n)
    (hB : IsMonomialMask g B) (hB' : IsMonomialMask g B')
    (hJ : Fintype.card K * Fintype.card J ≤ 2 ^ n) (hI : Fintype.card I + Fintype.card L ≤ 2 ^ n)
    {R : Finset K} (hK : R.card + l * cost g n ≤ Fintype.card K)
    (f : Pt I J K L L' → ℤ) (hf : Exposed R f) :
    ∃ (a : Observer K J L L' → ℤ) (b : K → Party K J I L L' → ℤ)
      (e : Pt I J K L L' → ℤ), ∀ x,
      f x = a (view B B' x) + (∑ k, b k (omitBlock k x)) + 2^l * e x := by
  induction l generalizing R f with
  | zero => exact ⟨0,0,f,by simp⟩
  | succ l ih =>
    rw [Nat.succ_mul] at hK
    obtain ⟨C,sub,_,hc⟩ := Finset.exists_subsuperset_card_eq (subset_univ R)
      (Nat.le_add_right R.card (cost g n)) (by rw [card_univ]; omega)
    obtain ⟨a,b,ha,hb,eq⟩ := bit_step hg hn hB hB' hJ hI sub hc.ge
      (fun x => (f x : F2)) (fun x y hv hu hw => congrArg (Int.cast : ℤ → F2) (hf x y hv hu hw))
    let α := fun v => ((a v).val : ℤ)
    let β := fun k v => ((b k v).val : ℤ)
    let r := fun x => f x - (α (view B B' x) + ∑ k, β k (omitBlock k x))
    have even (x) : (2 : ℤ) ∣ r x := by
      have zero : ((r x : ℤ) : ZMod 2) = 0 := by
        unfold r α β
        simp only [Int.cast_sub,Int.cast_add,Int.cast_sum,Int.cast_natCast,ZMod.natCast_zmod_val]
        exact sub_eq_zero.mpr (eq x)
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (r x) 2).mp zero
    have old : Exposed C (fun x => r x / 2) := by
      intro x y hv hu hw
      have e₀ : a (view B B' x) = a (view B B' y) := ha x y hv hu hw
      have e₁ (k) : b k (omitBlock k x) = b k (omitBlock k y) := hb k x y hv hu hw
      beta_reduce
      rw [show r x = r y by
        simp only [r,α,β,e₀,e₁,hf x y hv hu (fun k hk => hw k (sub hk))]]
    obtain ⟨u,v,e,ee⟩ := ih (R := C) (by omega) _ old
    refine ⟨fun z => α z + 2*u z,fun k z => β k z + 2*v k z,e,fun x => ?_⟩
    have re := Int.mul_ediv_cancel' (even x)
    have er := ee x
    rw [er] at re
    unfold r at re
    rw [sum_add_distrib,← mul_sum,pow_succ]
    linarith

def RingRef (q : ℕ) (B : (I → F2) →ₗ[F2] (K × J → F2) →ₗ[F2] (L → F2))
    (B' : (J → F2) →ₗ[F2] (I ⊕ L → F2) →ₗ[F2] (L' → F2)) :=
  ∀ F : (I → F2) → (K × J → F2) → ZMod q,
    ∃ (a : Observer K J L L' → ZMod q) (b : K → Party K J I L L' → ZMod q),
      ∀ x : Pt I J K L L', F x.t x.u = a (view B B' x) + ∑ k, b k (omitBlock k x)

theorem lift_referee [NeZero q] (e : q = 2^l) (hg : 2 ≤ g) (hn : 1 ≤ n)
    (hB : IsMonomialMask g B) (hB' : IsMonomialMask g B')
    (hJ : Fintype.card K * Fintype.card J ≤ 2 ^ n) (hI : Fintype.card I + Fintype.card L ≤ 2 ^ n)
    (hK : l * cost g n ≤ Fintype.card K) : RingRef q B B' := by
  intro F
  have he : Exposed (∅ : Finset K) (fun x : Pt I J K L L' => ((F x.t x.u).val : ℤ)) := by
    intro x y hv hu _
    have ht : x.t = y.t := funext fun i => congrFun hv (.inl i)
    simp only [ht,hu]
  obtain ⟨a,b,c,h⟩ := precision hg hn hB hB' hJ hI (l := l) (by simpa using hK) _ he
  refine ⟨fun z => a z,fun k z => b k z,fun x => ?_⟩
  have hz : (2 : ZMod q)^l = 0 := by
    rw [← Nat.cast_ofNat (R := ZMod q) (n := 2),← Nat.cast_pow,← e,ZMod.natCast_self]
  have ht := congrArg (Int.cast : ℤ → ZMod q) (h x)
  simpa only [Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_add,Int.cast_sum,Int.cast_mul,
    Int.cast_pow,Int.cast_ofNat,hz,zero_mul,add_zero] using ht

end Pke.NormalForm.Retire
