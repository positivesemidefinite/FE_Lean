module
public import FE.CubeDecoder
public import FE.Lifting
public import ThreeXors.Pads.TwoPartDecomposition.BilinearMasks
public import Foundations.Math.Roots
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! For large `γ`, masks at scale `γ` give the referee lemma for `γ ^ 4` players and strings of at most `γ ^ A` bits
(`exists_isReferee_of_isMask`). The parameters of the forehead lemma at scale `t` are chosen as powers of a root of
`t` (`exists_foreheadScale`). -/

open scoped Classical

section
noncomputable section

namespace Pke.NormalForm

open Finset

variable {I J L : Type} [Finite J] {B : (I → F2) →ₗ[F2] (J → F2) →ₗ[F2] (L → F2)}

theorem IsMask.isMonomialMask {γ : ℕ} (hγ : 1 ≤ γ) (h : IsMask γ B) : IsMonomialMask (32 * γ) B := by
  classical
  intro T S hT hS
  obtain ⟨m, hm⟩ : ∃ m, m = #S / γ := ⟨_, rfl⟩
  have hTm : 32 * #T ≤ m := by
    rw [hm, Nat.le_div_iff_mul_le hγ]
    linarith
  have hSm : #S < γ * (m + 1) := hm ▸ Nat.lt_mul_div_succ _ hγ
  obtain ⟨P, R, hP, hR, hmono⟩ := exists_monom_eq_prod (Fin m) (s := γ) (S := S)
    (by simpa [hm] using Nat.div_mul_le_self #S γ)
  rw [Fintype.card_fin] at hR
  obtain ⟨ℓ, ψ, Θ, hΘ⟩ := exists_decoder (ι := T) (e := m / 8 - #T) (m := m)
    (by rw [Fintype.card_coe]; omega) fun t => ∏ i, t i
  choose V hV using fun i => h (ℓ i ∘ₗ LinearMap.funLeft F2 F2 Subtype.val) (P i) (hP i).ge
  refine ⟨fun u z => Θ (fun i => monom (P i) u) (fun i => V i u z) * monom R u, fun t w => ?_⟩
  -- the mask's error terms
  let v (i : Fin m) (u : J → F2) : F2 := V i u (w + B t u) + ℓ i (fun j => t j) * monom (P i) u
  have hv (i : Fin m) : DegLE (v i) (γ - 1) := hP i ▸ hV i t w
  have hVv (i : Fin m) (u : J → F2) : V i u (w + B t u) = monom (P i) u * ℓ i (fun j => t j) + v i u := by
    rw [mul_comm, add_left_comm, ZModModule.add_self, add_zero]
  have heq (u : J → F2) :
      Θ (fun i => monom (P i) u) (fun i => V i u (w + B t u)) * monom R u + monom T t * monom S u =
        ∑ A : Finset (Fin m) with m / 8 - #T < #A,
          ψ A (fun j => t j) * ((∏ i ∈ A, v i u) * (∏ i ∈ Aᶜ, monom (P i) u) * monom R u) := by
    have hφ : ∏ i : T, t i = monom T t := prod_coe_sort T t
    simp only [hVv, hΘ, hmono, hφ, add_mul, sum_mul]
    rw [add_right_comm, mul_comm (monom T t), mul_right_comm, ZModModule.add_self, zero_add]
    exact sum_congr rfl fun A _ => by ring
  refine (DegLE.sum _ fun A hA => ?_).congr heq
  have hdeg := (DegLE.const (d := 0) (ψ A fun j => t j)).mul (((DegLE.prod A fun i _ => hv i).mul
    (DegLE.prod Aᶜ (d := fun _ => γ) fun i _ => degLE_monom (hP i).le)).mul (degLE_monom (S := R) le_rfl))
  refine hdeg.mono (le_shrink (k := #A) (by omega) ?_ ?_)
  · have hc := card_add_card_compl A
    obtain ⟨γ, rfl⟩ := Nat.exists_eq_add_of_le' hγ
    rw [Fintype.card_fin] at hc
    simp only [sum_const, smul_eq_mul, Nat.add_sub_cancel, zero_add]
    have hc' : m * (γ + 1) = (#A + #Aᶜ) * (γ + 1) := by rw [hc]
    rw [← hR, hc']
    exact le_of_eq (by ring)
  · have hA' : m + 1 ≤ 32 * #A := by
      have := (mem_filter.1 hA).2
      omega
    nlinarith

end Pke.NormalForm
end
end
