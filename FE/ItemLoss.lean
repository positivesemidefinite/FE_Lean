module
public import FE.UseSmall
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Quantitative estimates for a polynomial-size circuit decomposed into
small garbling items. The outer security parameter is the tag length b. -/
noncomputable section
namespace CompactFE.Dynamic.Extension
open Target Concrete Complexity Cryptography Filter Topology
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {κ c₀ a₀ p b d t m c n : ℕ} {I Y : Type} {run : I → Str p → Y} {ρ : ℝ}

theorem generator_loss (hb : 40 ≤ b) (hi : b^2 ≤ level ρ d) (hd : level ρ d ≤ d)
    (hs : samples d ≤ 2^b) :
    (2:ℝ)^b * (samplingLoss d + Concrete.error ρ d) ≤ 1 / 2^(20*b) := by
  let x : ℝ := 2^b
  have hx : 4 ≤ x := le_trans (by norm_num : (4:ℝ) ≤ 2^2) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hs' : (samples d : ℝ) ≤ x := by unfold x; exact_mod_cast hs
  have ex (i : ℕ) (h : 24*b ≤ i) : 1/(2:ℝ)^i ≤ 1/x^24 := by
    unfold x
    rw [← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have h₀ : 24*b ≤ level ρ d := by nlinarith
  have h₁ := ex (d^2) (by nlinarith)
  have h₂ := ex (2*d) (by omega)
  have h₃ := ex (level ρ d) h₀
  unfold samplingLoss Concrete.error
  rw [div_pow,one_pow,mul_comm 20 b,pow_mul (2:ℝ) b 20]
  change x * (_ + _) ≤ 1/x^20
  calc _ ≤ x * ((x*(4*(1/x^24)) + 1/x^24) + 1/x^24) := by gcongr
       _ ≤ _ := by
         field_simp
         nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg x)]

theorem single_loss (hb : 1 ≤ b) (hl : n ≤ b) (hm : 20*b ≤ 2^m) :
    Job.loss n m (20*b) ≤ 1/(2:ℝ)^(18*b) := by
  have a : (2:ℝ)^n / 2^(20*b) ≤ 1 / 2^(18*b+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have c : 1/(2:ℝ)^2^m ≤ 1/2^(18*b+1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  exact (add_le_add a c).trans_eq (by rw [pow_succ]; field_simp; ring)

variable (E : Extension κ c₀ run)
def Counts (b : ℕ) :=
  E.count ≤ 2^b ∧ E.wires ≤ 2^b ∧ 2*(1*p+1)*p+1 ≤ 2^b ∧ E.n+2 ≤ 2^b ∧
  Fintype.card (GC.Nodes (E.n+2) E.f.1 E.f.2.1) ≤ 2^b

theorem cost_loss (hb : 40 ≤ b) (ht : p ≤ b) (h : E.Counts b)
    (hL : E.L ≤ b) (he : E.β = 20*b) (hm : 20*b ≤ 2^E.m)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (low : ζ ≤ 1/(2:ℝ)^(20*b)) :
    E.loss ζ ≤ Job.loss b m (6*b) := by
  obtain ⟨j,v,miss,inputs,nodes⟩ := h
  have a := single_loss (by omega : 1 ≤ b) hL hm
  let x : ℝ := 2^b
  have hx : 4 ≤ x := le_trans (by norm_num : (4:ℝ) ≤ 2^2) (pow_le_pow_right₀ (by norm_num) (by omega))
  have lift {y : ℕ} (e : y ≤ 2^b) : (y : ℝ) ≤ x := by unfold x; exact_mod_cast e
  have jm := lift j
  have vm := lift v
  have mm := lift miss
  have ni := lift inputs
  have ng := lift nodes
  have ex : (2:ℝ)^p ≤ x := pow_le_pow_right₀ (by norm_num) ht
  have iz : ζ ≤ 1/x^18 := low.trans
    (one_div_le_one_div_of_le (by positivity) (by unfold x; rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)))
  rw [mul_comm 18 b,pow_mul] at a
  change Job.loss _ _ _ ≤ 1/x^18 at a
  apply le_trans _ (le_add_of_nonneg_right (show 0 ≤ Job.error m by unfold Job.error; positivity))
  unfold loss Layout.loss missingLoss tableLoss
  rw [he,mul_comm 6 b,pow_mul]
  let e := x*(1/x^18)
  have pos : 0 ≤ Job.loss E.L E.m (20*b) := by unfold Job.loss Job.error; positivity
  calc _ ≤ e + x*((e+x*e) + ((e+e)+(e+e)) + (e+x*e)) + e := by
         dsimp only [e]
         gcongr
       _ ≤ x / x^6 := by
         dsimp only [e]
         field_simp
         have high : (4:ℝ)^9 ≤ x^9 := pow_le_pow_left₀ (by norm_num) hx _
         nlinarith [show 24*x^2 ≤ x^12 by
           have hxx : (4:ℝ)^10 ≤ x^10 := pow_le_pow_left₀ (by norm_num) hx _
           nlinarith [mul_le_mul_of_nonneg_right hxx (sq_nonneg x)]]

end CompactFE.Dynamic.Extension
