module
public import FE.ItemLoss
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Sufficient gate counts for the extension, with fixed internal
dimension and obfuscation parameters. No separate loss inequality or
inner assumption is used. -/
noncomputable section
namespace CompactFE.Dynamic.Extension
open Target Concrete Complexity Cryptography Filter Topology Arrays
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 4200000
variable {κ c₀ a₀ p b d t m c n u : ℕ} {I Y : Type} {run : I → Str p → Y} {ρ : ℝ}

theorem wire_budget (hb : 40 ≤ b) (hp : p ≤ b) (hi : b^2 ≤ level ρ d) :
    2^(10*b)+(2*2^(10*b)+1)*2 + 2^b*2^b ≤ 2^(16*b) ∧
    2^(10*b)+1*(2^b*2^b)+(1*p+1)*(p*(2^b*2^b)) ≤ 2^(16*b) ∧
    2^(16*b)+2^b*2^b ≤ hardness ρ d := by
  have H := Le.pow2 (10*b)
  have w := (Le.pow2 b).mul (Le.pow2 b)
  have h := (Le.self p).mono hp
  have h₁ := ((Le.self 1).mul h).succ.mul (h.mul w)
  refine ⟨((H.add ((((Le.pow2 1).mul H).succ).mul (Le.pow2 1))).add w).mono (by omega),
    ((H.add ((Le.self 1).mul w)).add h₁).mono (by omega),?_⟩
  have h₂ : 16*b+1 ≤ b^2 := by nlinarith
  exact ((Le.pow2 (16*b)).add w).mono (by omega)

variable (E : Extension κ c₀ run)
theorem fail_small (hb : 40 ≤ b) (hj : E.count ≤ 2^b) (hm : 20*b ≤ 2^E.m) :
    E.fail ≤ Job.error (Nat.clog 2 (6*b)) := by
  have hclog : 2^Nat.clog 2 (6*b) ≤ 12*b := by
    have le := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < 6*b)
    have pos := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < 6*b)
    have e : 2^Nat.clog 2 (6*b) = 2^(Nat.clog 2 (6*b) - 1)*2 := by
      rw [← pow_succ,Nat.sub_add_cancel pos]
    rw [Nat.pred_eq_sub_one] at le; omega
  unfold fail Job.error
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h : (E.count:ℝ) ≤ 2^b := by exact_mod_cast hj
  apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

structure Budget (O : Obf κ c₀ a₀) (u b : ℕ) : Prop where
  dimension : E.d = Target.dim u b
  accurate : Construction.Accurate E.pos E.draw
  input : p ≤ b
  scale : E.m = Arrays.size (20*b)
  width : E.L ≤ b
  exponent : E.β = 20*b
  inner : ∀ a, Selected (E.jobs a).p E.β
  counts : E.Counts b
  processing : E.layout.Costs (E.items O) (2^(6*b)) (2^(10*b))
  circuit : HasCirc (fun w : Stretch.State E.d => raw E.draw.sampler w.1 w.2) (2^b)
  tree : len (Str (longSeed E.d) × Str (longSeed E.d)) ≤ 2^b
  pads : Draw.indexWork (Pke.Garble.Pads (longSeed E.d) (GC.Nodes (E.n+2) E.f.1 E.f.2.1)) E.d ≤ 2^b

theorem sufficient {O : Obf κ c₀ a₀} (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ)
    (h : E.Budget O u b) (hb : 40 ≤ b) (hm : 20*b ≤ 2^Arrays.size (20*b))
    (hs : samples (Target.dim u b) ≤ 2^b) (large : 4^t ≤ b) :
    E.fail ≤ Job.error (Nat.clog 2 (6*b)) ∧
    E.Schedule O (2^(6*b)) (Job.loss b m (6*b)) ρ t := by
  have hd : b^2 ≤ level ρ E.d ∧ level ρ E.d ≤ E.d := by
    rw [h.dimension]; exact Target.scale hr hr' hu b (by omega)
  have e : 20*b ≤ 2^E.m := h.scale.symm ▸ hm
  obtain ⟨a,c,g⟩ := wire_budget hb h.input hd.1
  refine ⟨E.fail_small hb h.counts.1 e,?_,h.accurate,h.inner,by rw [h.exponent]; gcongr <;> omega,
    2^(10*b),2^(16*b),2^b,2^b,h.processing,h.circuit,h.tree,h.pads,a,c,g,?_⟩
  · have l : 4^t ≤ E.d := large.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (hd.1.trans hd.2))
    rw [h.dimension] at l ⊢
    exact ⟨_,(Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp l,rfl⟩
  · rw [Nat.cast_pow,Nat.cast_ofNat]
    exact E.cost_loss hb h.input h.counts h.width h.exponent e
      (by unfold samplingLoss Concrete.error; positivity)
      (generator_loss hb hd.1 hd.2 (by rw [h.dimension]; exact hs))
end CompactFE.Dynamic.Extension
