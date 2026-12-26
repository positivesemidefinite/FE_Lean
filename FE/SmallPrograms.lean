module
public import FE.Choice
public import FE.Link
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The small-program obfuscator, including the setting, length,
simultaneous correctness, and quantitative indistinguishability.
The two algorithms in ObfuscationWorks have uniform machine proofs. -/
noncomputable section
namespace CompactFE.Arrays
open ThreeXors.Paper Dynamic Filter Complexity Cryptography
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 4500000
variable {κ c₀ a₀ z T l m : ℕ} {ρ : ℝ}

theorem calibrated (hk : 0 < κ) (hr : 0 < ρ) (hr' : ρ < 1) (lwe : Assumption21 ρ) (z : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ s : Setting κ c₀, s.W = size T → s.j = index (unit T) →
      s.HypothesisFor z (size T) (2*T+2) := by
  obtain ⟨c,h,i₀,transfer⟩ := from_arithmetic hr hr' lwe
  filter_upwards [setting hk hr c₀ z c h i₀] with T ht
  obtain ⟨u,hW,hj,H⟩ := ht
  intro s hw hj'
  have e : s = u := Setting.ext (hw.trans hW.symm) (hj'.trans hj.symm)
  exact e.symm ▸ transfer _ _ _ _ H

theorem error (hl : l ≤ T) (hm : 2*T+2 ≤ 2^m) :
    (2:ℝ)^l / 2^(2*T+2) + 1/2^2^m ≤ 1/2^T := by
  have a : (2:ℝ)^l / 2^(2*T+2) ≤ 1/2^(T+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have b : 1/(2:ℝ)^2^m ≤ 1/2^(T+1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact (add_le_add a b).trans_eq (by rw [pow_succ]; field_simp; ring)

def Guarantee (O : Obf κ c₀ a₀) (p : ObfuscatorParameters κ c₀) (T : ℕ) :=
  (∀ c, ((Small.publish p (O p) c).pr fun w => ∃ x, (O p w.1).eval (w.2,x) ≠ c.run x)
        ≤ 1 / 2 ^ 2 ^ p.m) ∧
  (∀ c c', c.run = c'.run → Indist (2^T) (1/2^T)
      (Small.publish p (O p) c) (Small.publish p (O p) c'))

theorem small_programs (hr : 0 < ρ) (hr' : ρ < 1) (lwe : Assumption21 ρ) :
    ∃ κ > 0, ∃ c₀ a₀ z, ∃ O : Obf κ c₀ a₀, ObfuscationWorks κ c₀ a₀ z O ∧
    ∀ g k : ℕ, ∀ᶠ T : ℕ in atTop, ∀ l ≤ T, ∀ t ≤ T^g, ∃ p : ObfuscatorParameters κ c₀,
      p.l = l ∧ p.t = t ∧ p.W = size T ∧ p.j = index (unit T) ∧ p.m = size T ∧
      (a₀ * (p.U^2 * p.m))^k ≤ T ∧ 2*T+2 ≤ 2^p.m ∧ Guarantee O p T := by
  obtain ⟨κ,hκ,c₀,a₀,z,O,hO⟩ := Construction.provider
  obtain ⟨c,h,i₀,transfer⟩ := from_arithmetic hr hr' lwe
  refine ⟨κ,hκ,c₀,a₀,z,O,hO,fun g k => ?_⟩
  filter_upwards [setting hκ hr c₀ z c h i₀,output (κ := κ) (c₀ := c₀) a₀ k,
    tendsto_size.eventually (eventually_ge_atTop c₀),reserve g] with T hT len big lim
  obtain ⟨s,hW,hj,H⟩ := hT
  intro l hl t ht
  let p : ObfuscatorParameters κ c₀ :=
    { toSetting := s, m := size T, isScale := big, l := l, t := t,
      small := ⟨hl.trans ((show T ≤ 2*T+2 by omega).trans lim.1),ht.trans lim.2⟩ }
  obtain ⟨good,priv⟩ := Small.finite hO p (2*T+2) (transfer s z _ _ H)
  refine ⟨p,rfl,rfl,hW,hj,rfl,len p hj rfl,lim.1,good,fun a b e =>
    (priv a b e).mono (Nat.pow_le_pow_right (by decide) (by omega)) (error hl lim.1)⟩

end CompactFE.Arrays
