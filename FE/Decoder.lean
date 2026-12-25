module
public import FE.Intervals
@[expose] public section


/-! Error analysis of the recursive interval decoder. All inequalities
hold for zero-sized subintervals as well. -/
noncomputable section
namespace CompactFE.Interval
open Cryptography Complexity
open scoped Classical
set_option maxHeartbeats 2600000
variable {X : Type} [Inhabited X] [Fintype X] {s : List X} {M L N c : ℕ}
variable {μ : Law X} {w : X → ℕ}

def allowance (c m : ℕ) : ℝ := if m = 0 then 0 else ((c:ℝ)+1)^m

theorem allowance_step {m : ℕ} (hc : 0 < c) :
    (c:ℝ) * (1+1/(c:ℝ)+allowance c m) ≤ allowance c (m+1) := by
  have pos : 0 < (c:ℝ) := by exact_mod_cast hc
  cases m with
  | zero =>
    simp [allowance]
    field_simp
    linarith
  | succ m =>
    have h : (c:ℝ)+1 ≤ ((c:ℝ)+1)^(m+1) := le_self_pow₀ (by linarith) (by omega)
    simp only [allowance,Nat.succ_ne_zero,if_false,pow_succ _ (m+1)]
    rw [mul_add,mul_add,mul_one,mul_one_div_cancel pos.ne']
    linarith

omit [Inhabited X] in
theorem trim (s : List X) (p : X → ℝ) (hp : ∀ x, p x ≤ 1) :
    μ.ex p ≤ (∑ x ∈ s.toFinset, μ.mass x * p x) + μ.pr (· ∉ s) := by
  classical
  rw [Law.ex_eq_sum_mass,← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s)]
  have e : (Finset.univ.filter (· ∈ s)) = s.toFinset := by ext; simp
  rw [e]
  apply add_le_add_right
  apply le_trans (Finset.sum_le_sum (s := Finset.univ.filter (· ∉ s)) fun x _ =>
    mul_le_of_le_one_right (μ.mass_nonneg x) (hp x))
  rw [← Law.pr_mem]
  simp

theorem intervals (h : Table μ s N c M w) {m : ℕ} (hL : L ≤ N) (E : (Fin m → X) → Prop) :
    L*(μ.iid (Fin m)).pr E ≤ hits L (decode s M w m L) E + m*μ.pr (· ∉ s)*L + allowance c m := by
  classical
  induction m generalizing L with
  | zero =>
    change L*(Law.pi (fun _ : Fin 0 => μ)).pr E ≤ _
    rw [Law.pi_of_isEmpty _ (Fin.elim0 : Fin 0 → X),Law.pr_pure]
    by_cases h : E Fin.elim0 <;> simp [hits,decode,allowance,h]
  | succ m ih =>
    let b := block M w L
    let tail := μ.pr (· ∉ s)
    let e (x : X) (v : Fin m → X) := E (Fin.cons x v)
    let p (x : X) := (μ.iid (Fin m)).pr (e x)
    let g (x : X) (t : ℕ) : Fin (m+1) → X := Fin.cons x (decode s M w m (b x) t)
    have hb : (s.map b).sum ≤ L := room h L
    have split : (μ.iid (Fin (m+1))).pr E = μ.ex p := by
      change (Law.pi (fun _ : Fin (m+1) => μ)).pr E = _
      rw [Law.pi_finCons]
      rfl
    have each (x : X) (hx : x ∈ s) :
        (L:ℝ)*(μ.mass x*p x) ≤ hits (b x) (g x) E + (m:ℝ)*tail*b x + (1+1/(c:ℝ)+allowance c m) := by
      have l : b x ≤ N := (capacity hb x hx).trans hL
      have hh := ih l (e x)
      change b x*p x ≤ hits (b x) (g x) E + (m:ℝ)*tail*b x + allowance c m at hh
      have pp : 0 ≤ p x := Law.pr_nonneg _ _
      have pl : p x ≤ 1 := Law.pr_le_one _ _
      rw [← mul_assoc]
      have r : L*μ.mass x ≤ (b x:ℝ)+(1+1/(c:ℝ)) := rounding h hL x hx
      nlinarith [mul_le_mul_of_nonneg_right r pp,
        mul_le_of_le_one_right (by positivity : 0 ≤ 1+1/(c:ℝ)) pl]
    have low := Finset.sum_le_sum (s := s.toFinset) (fun x hx => each x (List.mem_toFinset.mp hx))
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,
      nsmul_eq_mul] at low
    have first := count_scan b s g E L hb
    rw [← List.sum_toFinset _ h.unique] at first
    change (∑ x ∈ s.toFinset, hits (b x) (g x) E) ≤ hits L (decode s M w (m+1) L) E at first
    have mid : (∑ x ∈ s.toFinset, (b x:ℝ)) ≤ L := by
      rw [← List.sum_toFinset _ h.unique] at hb
      exact_mod_cast hb
    have ht : 0 ≤ tail := Law.pr_nonneg _ _
    have last : (s.toFinset.card:ℝ) * (1+1/(c:ℝ)+allowance c m) ≤ allowance c (m+1) := by
      apply le_trans _ (allowance_step h.positive)
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast (List.toFinset_card_le (l := s)).trans h.size
      · unfold allowance; split <;> positivity
    rw [split,Nat.cast_succ]
    have tr := mul_le_mul_of_nonneg_left (trim (μ := μ) s p (fun _ => Law.pr_le_one _ _))
      (Nat.cast_nonneg (α := ℝ) L)
    have middle := mul_le_mul_of_nonneg_left mid (by positivity : 0 ≤ (m:ℝ)*tail)
    unfold tail at *
    linarith

end CompactFE.Interval
