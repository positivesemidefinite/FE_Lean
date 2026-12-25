module
public import FE.LWE
public import Shared.Probability.Basic
@[expose] public section


/-! A finite-tape approximation lemma. Keep the integer parts of the
masses on a high probability set. Assign surplus seeds to a default value.
This proves an existence and distance bound, without a running time claim. -/
noncomputable section
namespace CompactFE
open Cryptography Complexity
open scoped Classical

theorem round_law {X Ω : Type} [Nonempty X] [Fintype Ω] [Nonempty Ω]
    (μ : Law X) (s : Finset X) :
    ∃ f : Ω → X, Close (μ.pr (· ∉ s) + s.card / (Fintype.card Ω : ℝ)) μ (law f) := by
  let N := Fintype.card Ω
  have hn : (0:ℝ) < N := by exact_mod_cast Fintype.card_pos
  let count (x : s) := ⌊μ.mass x.val * N⌋₊
  let J := Σ x : s, Fin (count x)
  have size : Fintype.card J ≤ Fintype.card Ω := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have h : (∑ x : s, (count x : ℝ)) ≤ N := by
      calc
        _ ≤ ∑ x : s, μ.mass x.val * N := Finset.sum_le_sum fun x _ =>
          Nat.floor_le (mul_nonneg (μ.mass_nonneg _) hn.le)
        _ = μ.pr (· ∈ s) * N := by rw [← Finset.sum_mul,Law.pr_mem,← Finset.sum_attach s μ.mass]; rfl
        _ ≤ N := mul_le_of_le_one_left hn.le (μ.pr_le_one _)
    exact_mod_cast h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  let f := Function.extend e (fun x : J => x.1.val) (fun _ => Classical.arbitrary X)
  refine ⟨f,close_of_pr_le ?_⟩
  have each (x : X) (h : x ∈ s) : μ.mass x ≤ (law f).mass x + 1 / N := by
    let y : s := ⟨x,h⟩
    have le : count y ≤ (Finset.univ.filter fun z => f z = x).card := by
      rw [← Fintype.card_fin (count y), ← Finset.card_univ]
      refine Finset.card_le_card_of_injOn (fun i => e ⟨y,i⟩) ?_ ?_
      · intro i _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.injective.extend_apply _ _ _⟩
      · intro i _ j _ eq
        exact eq_of_heq (Sigma.mk.inj (e.injective eq)).2
    rw [law, Law.mass_map, pr_unif]
    change μ.mass x ≤ _ / (N:ℝ) + 1 / N
    rw [← add_div, le_div_iff₀ hn]
    exact (Nat.lt_floor_add_one (μ.mass x * N)).le.trans
      (add_le_add (show (count y:ℝ) ≤ _ by exact_mod_cast le) le_rfl)
  intro E
  let T := s.filter E
  have h : μ.pr (· ∈ T) ≤ (law f).pr E + s.card / (N:ℝ) := by
    rw [Law.pr_mem]
    apply (Finset.sum_le_sum (s := T) (fun x hx => each x (Finset.mem_filter.mp hx).1)).trans
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div, ← Law.pr_mem]
    exact add_le_add (Law.pr_mono _ fun _ h => (Finset.mem_filter.mp h).2)
      (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_filter_le s E) hn.le)
  have bound : μ.pr E ≤ μ.pr (· ∈ T) + μ.pr (· ∉ s) := by
    apply Law.pr_le_add
    intro x hx
    by_cases h : x ∈ s
    · exact .inl (Finset.mem_filter.mpr ⟨h,hx⟩)
    · exact .inr h
  change _ ≤ (law f).pr E + (μ.pr (· ∉ s) + s.card / (N:ℝ))
  linarith
end CompactFE
