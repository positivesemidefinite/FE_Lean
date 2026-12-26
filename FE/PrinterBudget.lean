module
public import FE.SharedPrint
public import FE.ItemCompiler
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! All item printers fit in the reduction's budget. Only the single
program's parameters enter the provider's runtime polynomial. -/
noncomputable section
namespace CompactFE.Dynamic
open Complexity Cryptography Filter Topology Arrays Shared ThreeXors.Paper
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1060000
variable {κ c₀ a₀ z u c b : ℕ} {O : Obf κ c₀ a₀}

def polyWork (u b : ℕ) := 2*(20*b + 100*(20*b) + 20*b + b + priceAt u b) + 14

theorem printer_bound (κ c₀ a₀ u c : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ P : ObfuscatorParameters κ c₀, Selected P (20*b) →
      P.l ≤ b → P.t = priceAt u b →
      work P a₀ ^ c + 4*(P.l+P.t+P.t)^2 ≤ 2^(4*b) := by
  have large : Tendsto (fun b : ℕ => 20*b) atTop atTop :=
    tendsto_atTop.2 fun k => by filter_upwards [eventually_ge_atTop k] with b hb using by omega
  have hp := price_poly u
  have h₀ : PolyBounded (fun b => polyWork u b ^ c) := by unfold polyWork; fun_prop
  have h₁ : PolyBounded (fun b => 4*(b+priceAt u b+priceAt u b)^2) := by fun_prop
  filter_upwards [large.eventually (Arrays.output (κ := κ) (c₀ := c₀) a₀ 2),
    large.eventually (subpower 1),Construction.beats_poly h₀,Construction.beats_poly h₁,
    eventually_ge_atTop (20*c^2+1)] with b he hs hc hd hb
  intro P sel hl ht
  obtain ⟨hw,hj,hm⟩ := sel
  have ls : P.length a₀ ^ c ≤ 2^b := by
    unfold ThreeXors.Paper.Parameters.length
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    apply (Nat.mul_le_mul_right _ (he _ hj hm)).trans
    rw [sq b, mul_comm 20 b, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [pow_one] at hs
  have ij : P.j ≤ 100 * (20*b) := by
    rw [hj,index]
    exact Nat.mul_le_mul_left _ ((show (Arrays.unit (20*b))^11 ≤ size (20*b) from Nat.lt_two_pow_self.le).trans hs)
  have w : work P a₀ ≤ polyWork u b * P.length a₀ := by
    unfold work polyWork
    have H := Nat.le_mul_of_pos_right (2*(20*b+100*(20*b)+20*b+b+priceAt u b)+12)
      (show 0 < P.length a₀ by unfold ThreeXors.Paper.Parameters.length; positivity)
    rw [show 2*(20*b+100*(20*b)+20*b+b+priceAt u b)+14 =
        (2*(20*b+100*(20*b)+20*b+b+priceAt u b)+12)+2 by omega,add_mul]
    omega
  have cap : work P a₀ ^ c ≤ 2^b*2^b :=
    (Nat.pow_le_pow_left w _).trans ((mul_pow ..).le.trans (Nat.mul_le_mul hc ls))
  have sec : 4*(P.l+P.t+P.t)^2 ≤ 2^b := by
    rw [ht]
    exact (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right hl _) _) 2)).trans hd
  exact ((Le.down ((Le.pow2 b).mul (Le.pow2 b)) cap).add (Le.down (Le.pow2 b) sec)).mono (by omega)

theorem printers (h : ObfuscationWorks κ c₀ a₀ z O) (u : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ {I V J : Type} [Fintype V] [Fintype J] {p k : ℕ}
      {run : ItemState I V J p k → Str p → F2} (B : Job κ c₀ run), Joint B →
      Selected B.p (20*b) → B.p.l ≤ b → B.p.t = priceAt u b →
      ∀ i i' d t r, HasCirc (fun x : Data V J F2 p k => B.fixed O (i,i',d,.inr (t,x)) r)
        (2^(4*b)) := by
  obtain ⟨c,hc⟩ := circuits_of_provider h
  filter_upwards [printer_bound κ c₀ a₀ u c] with b hb
  intro I V J _ _ p k run B joint sel hl ht i i' d t r
  exact (print_joint B O (hc _).1 joint i i' d t r).mono (hb _ sel hl ht)
end CompactFE.Dynamic
