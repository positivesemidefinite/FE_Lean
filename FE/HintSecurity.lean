module
public import FE.HintLaw
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Reduction from a randomized worst-case hint solver to a
distinguisher for the list, using only translations and projections. -/
noncomputable section
namespace CompactFE.Hint
open Cryptography Complexity ThreeXors.Paper Binary
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {q d p n r S H : ℕ} [NeZero q] [NeZero n] {ε : ℝ} (e : Fin p ↪ Fin n)

theorem shift_price (hp : 0 < p) (x : Data q p n) :
    HasCirc (fun w : Data q p n => w + x) (price q p (Fintype.card (Pos n))) := by
  apply HasCirc.pi_const
  intro j
  have hc : HasCirc (fun w : Data q p n => (w j).1 + (x j).1) (p*gate q) := by
    conv_rhs => rw [← Fintype.card_fin p]
    exact HasCirc.pi_const fun i => unary (fun w : Data q p n => (w j).1 i)
      (by fun_prop) (· + (x j).1 i)
  apply (hc.prodMk (unary (fun w : Data q p n => (w j).2) (by fun_prop) (· + (x j).2))).mono
  have h : gate q ≤ q*q*(2*Nat.clog 2 q + 2*q) := by
    apply Nat.mul_le_mul_left
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      (Nat.lt_pow_self (by decide : 1 < 2) (n := q)).le
    omega
  calc
    _ ≤ p*(2*gate q) := by nlinarith [Nat.mul_le_mul_right (gate q) hp]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)

theorem indist (hp : 0 < p) (c : Data q p n → Code n) (wire : IsProj c)
    {R : Law (Data q p n)}
    (security : Indist (S + price q p (Fintype.card (Pos n))) ε R (unif _)) (θ : F2) :
    Indist S ε (test e c R θ) (ideal c) := by
  rw [← uniform_test e c θ]
  apply Indist.bind
  intro y
  exact security.map ((wire.prodMk (IsProj.const (arrange y))).comp_circ
    (shift_price hp (move e q θ y))) le_rfl

theorem solver (A : View n → Law F2) (h : circuits.Computes A S)
    {P Q : Law (View n)} (sec : Indist S ε P Q) (θ : F2) :
    |(P.bind A).pr (· = θ) - (Q.bind A).pr (· = θ)| ≤ ε := by
  obtain ⟨r,C,cost,spec⟩ := h
  simp only [funext spec, Law.pr_bind,law,Law.pr_map]
  unfold Law.pr
  rw [Law.ex_comm P,Law.ex_comm Q]
  exact Law.abs_ex_sub_le_const _ fun i => sec.accept (cost i) θ

theorem fair (ν : Law F2) : (unif F2).ex (fun θ => ν.pr (· = θ)) = 1/2 := by
  unfold Law.pr
  rw [Law.ex_comm]
  refine Eq.trans ?_ (ν.ex_const (1/2))
  apply Law.ex_congr
  intro y
  change (unif F2).pr (fun θ => y = θ) = _
  simpa [eq_comm,F2,ZMod.card] using pr_unif_eq y

theorem hard (i : ℕ) (hi : 1 ≤ i) (hp : 0 < p)
    (len : slots (modulus (4^i)) p ≤ n) (skip : ∀ t, e t ≠ 0)
    {f : Str (coins (4^i)) → Vec (modulus (4^i)) (p+1)} (hf : bounded (4^i) f)
    (sec : Indist (S + price (modulus (4^i)) p (Fintype.card (Pos n))) ε
      (batch (Pos n) (law f)) (unif _))
    (loss : ε < 1/(S:ℝ)) : HintIsHardAt n S := by
  obtain ⟨c,wire,runs⟩ := code e (NeZero.pos n) len
  intro A hA
  by_contra! h
  let R := batch (Pos n) (law f)
  let score := fun θ => ((test e c R θ).bind A).pr (· = θ)
  let base := fun θ => ((ideal c).bind A).pr (· = θ)
  have hlo (θ) : 1/2 + 1/(S:ℝ) ≤ score θ := by
    unfold score R
    rw [real_test e i hi hf c runs]
    simp only [Law.bind_bind,Law.pr_bind]
    apply Law.const_le_ex
    intro ω
    apply Law.const_le_ex
    intro y
    have t := h (c (clean f ω (x e θ ω.1) y)) (x e θ ω.1)
    rw [head e skip] at t
    exact t
  have hu : |(unif F2).ex score - (unif F2).ex base| ≤ ε :=
    Law.abs_ex_sub_le_const _ fun θ => solver A hA (indist e hp c wire sec θ) θ
  have l := (unif F2).const_le_ex hlo
  have hb : (unif F2).ex base = 1/2 := fair _
  linarith [(abs_le.mp hu).2]
end CompactFE.Hint
