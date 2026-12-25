module
public import FE.Residue
@[expose] public section


/-! No exceptional seeds in the bound on the magnitude of the noise,
including the unused end of every decoding interval. -/
noncomputable section
namespace CompactFE.Interval
open Cryptography Complexity
open scoped Classical
set_option maxHeartbeats 2400000
variable {d m : ℕ} {X : Type} [Inhabited X]

theorem scan_mem (b : X → ℕ) (s : List X) (t : ℕ) :
    (scan b s t).1 ∈ s ∨ (scan b s t).1 = default := by
  induction s generalizing t with
  | nil => simp [scan]
  | cons x s ih =>
    rw [scan]; split
    · simp
    · exact (ih _).imp_left (List.mem_cons_of_mem x)

theorem decoded (s : List X) (h : default ∈ s) (M : ℕ) (w : X → ℕ)
    (L t : ℕ) (i : Fin m) : decode s M w m L t i ∈ s := by
  induction m generalizing L t with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [decode,Fin.cons_zero]
      exact (scan_mem _ _ _).elim id (fun e => e.symm ▸ h)
    | succ i =>
      simp only [decode,Fin.cons_succ]
      exact ih _ _ _

theorem zero_mem (hd : 0 < d) : (default : ZMod (modulus d)) ∈ sorted (clip d) := by
  have h : ∀ q : ℕ, (default : ZMod q) = 0 := by
    intro q; cases q <;> rfl
  rw [h,mem_sorted]
  apply Finset.mem_image.mpr
  have ha : 0 < (d:ℤ)^2 := by positivity
  exact ⟨0,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by simp⟩

theorem sample_mem (hd : 0 < d) (x : Str (coins d)) (i : Fin (samples d)) :
    sampler hd x i ∈ clip d :=
  mem_sorted.mp (decoded _ (zero_mem hd) _ _ _ _ i)

theorem sample_lift (hd : 0 < d) (x : Str (coins d)) :
    ∃ z : Fin (samples d) → ℤ, (∀ i, |z i| ≤ (d:ℤ)^2) ∧
      ∀ i, (z i : ZMod (modulus d)) = sampler hd x i := by
  choose z hz he using fun i => Finset.mem_image.mp (sample_mem hd x i)
  refine ⟨z,fun i => ?_,he⟩
  have hi := Finset.mem_Icc.mp (hz i)
  rw [abs_le]
  omega

theorem sum_support (hd : 0 < d) (x : Str (coins d)) :
    ∃ z : ℤ, |z| ≤ (samples d:ℤ)*(d:ℤ)^2 ∧
      (z : ZMod (modulus d)) = ∑ i, sampler hd x i := by
  obtain ⟨z,h,e⟩ := sample_lift hd x
  refine ⟨∑ i, z i,?_,by simp [e]⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))

theorem power_mod (i : ℕ) : modulus (4^i) = (4^i)^8 := by
  change 2^(8*Nat.log 2 ((2^2)^i)) = ((2^2)^i)^8
  rw [← pow_mul,Nat.log_pow (by decide),← pow_mul]
  ring_nf

theorem magnitude (i : ℕ) (hi : 1 ≤ i) :
    8 * (samples (4^i) * (4^i)^2) < modulus (4^i) := by
  rw [power_mod]
  by_cases first : i = 1
  · subst i; decide
  let d := 4^i
  have hd : 4 ≤ d := by exact Nat.le_self_pow (by omega) _
  have log : Nat.log 2 d ≤ d := Nat.log_le_self _ _
  have h₁ : samples d ≤ 64*d^2 := by
    unfold samples ell
    nlinarith [Nat.mul_le_mul_left (d+1) log]
  have h₂ : 512 < d^4 := by
    have h : 16 ≤ d := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : 2 ≤ i)
    exact lt_of_lt_of_le (by decide : 512 < 16^4) (Nat.pow_le_pow_left h _)
  calc
    _ ≤ 8*(64*d^2*d^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₁)
    _ = 512*d^4 := by ring
    _ < d^4*d^4 := Nat.mul_lt_mul_of_pos_right h₂ (by positivity)
    _ = _ := by unfold d; ring

end CompactFE.Interval
