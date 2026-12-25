module
public import FE.Decoder
@[expose] public section


/-! A concrete interval decoder with the exact seed length. -/
noncomputable section
namespace CompactFE.Interval
open Cryptography Complexity
open scoped Classical
set_option maxHeartbeats 2700000

def number : (p : ℕ) → Str p ≃ Fin (2^p)
  | 0 => by rw [pow_zero]; exact Equiv.ofUnique _ _
  | p+1 =>
    (Fin.consEquiv (fun _ : Fin (p+1) => F2)).symm.trans
      ((Equiv.prodCongr (Equiv.refl (Fin 2)) (number p)).trans
        (finProdFinEquiv.trans (finCongr (pow_succ' 2 p).symm)))

variable {X : Type} [Inhabited X] [Fintype X] {s : List X} {M p c m : ℕ}
variable {μ : Law X} {w : X → ℕ}

def sample (s : List X) (M : ℕ) (w : X → ℕ) (m p : ℕ) (x : Str p) :=
  decode s M w m (2^p) (number p x).val

theorem hits_eq (E : (Fin m → X) → Prop) :
    (law (sample s M w m p)).pr E = hits (2^p) (decode s M w m (2^p)) E / (2:ℝ)^p := by
  let f (z : Fin (2^p)) := decode s M w m (2^p) z.val
  change (law fun x => f (number p x)).pr E = _
  rw [law_equiv (number p),Law.pr,ex_law,ex_unif,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  unfold hits
  rw [← Fin.sum_univ_eq_sum_range]

theorem sample_close (h : Table μ s (2^p) c M w) :
    Close (m*μ.pr (· ∉ s) + ((c:ℝ)+1)^m / (2:ℝ)^p)
      (law (sample s M w m p)) (μ.iid (Fin m)) := by
  apply Close.symm
  apply close_of_pr_le
  intro E
  have one := intervals h le_rfl E
  rw [Nat.cast_pow,Nat.cast_ofNat] at one
  have extra : allowance c m ≤ ((c:ℝ)+1)^m := by
    unfold allowance; split <;> first | exact le_rfl | positivity
  rw [hits_eq]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^p)).mp
  rw [mul_add,mul_add,mul_div_cancel₀ _ (by positivity),mul_div_cancel₀ _ (by positivity)]
  linarith

end CompactFE.Interval
