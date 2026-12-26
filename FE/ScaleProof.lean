module
public import FE.SharedPads
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Simultaneous application of all three parts of the general
construction at both scales of one obfuscator. The remaining data
at this boundary are numerical bounds and modular identities. -/
noncomputable section
namespace CompactFE.Arrays
open ThreeXors ThreeXors.Paper LearningDnf LearningDnf.ManyKeys Filter
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {κ c₀ z L c q p B h a m β i₀ : ℕ} [NeZero q] {ρ : ℝ}

def Pieces (q p N z T L c B h τ Λ : ℕ) [NeZero q] :=
  ∀ f, z ≤ f → f ≤ 2*N → ∃ μ C cost u a b ℓ,
    Nonempty (Modular.Identity p q T f μ C cost) ∧
    Bounds p N f T μ C cost L c u a b ℓ B h τ Λ

def Decomposition (s : Setting κ c₀) (q p z L c B h : ℕ) [NeZero q] :=
  let N := s.U*z
  8*(2^s.j*(2^s.j*z)) ≤ N ∧
  ∃ T τ Λ, Generic.Room κ s.j z N (T+T) τ Λ ∧
    Pieces q p N z T (L+2^s.j*z) c B h τ Λ

theorem shared (s : Setting κ c₀) (hard : Instances c)
    (hints : Hints B h) (split : Split q p B) (d : Decomposition s q p z L c B h) :
    (s.tree z).HasPads (2^L) (1/(2:ℝ)^L) := by
  obtain ⟨few,T,τ,Λ,room,parts⟩ := d
  have pos : 0 < T + T := room.2.2.2.2.1
  letI : NeZero T := ⟨by omega⟩
  rw [← cast_inv,PadTree.hasPads_iff]
  apply Encryption.pads_of_arrays room few
  intro f lo hi
  obtain ⟨μ,C,cost,u,a,b,ℓ,⟨I⟩,w⟩ := parts f lo hi
  exact array hard hints split I w

structure Scale (s : Setting κ c₀) (q p z L c B h : ℕ) [NeZero q] : Prop where
  identity : Decomposition s q p z L c B h
  level : L ≤ B/4
  length : 4*(s.U*z)+3 ≤ B/16
  depth : h ≤ s.W
  hint : 2*((s.W+1)*z) ≤ B/16

def Certified (ρ : ℝ) (c h i₀ : ℕ) (s : Setting κ c₀) (a m β : ℕ) :=
  ∃ i ≥ i₀, ∀ z ∈ [m, s.U*m],
    Scale s (modulus (4^i)) (samples (4^i)-1) z (a*(β+s.U^2*m)) c (level ρ (4^i)) (h*(i+1))

theorem enough (hr : 0 < ρ) (hr' : ρ < 1) (lwe : Assumption21 ρ) :
    ∃ c h i₀ : ℕ, ∀ {κ c₀ : ℕ} (s : Setting κ c₀) (a m β : ℕ),
      Certified ρ c h i₀ s a m β → s.HypothesisFor a m β := by
  obtain ⟨c,hc⟩ := hard_instances
  obtain ⟨h₁,hint⟩ := Hint.hint_at_powers hr hr' lwe
  obtain ⟨h₂,shallow⟩ := Weak.shallow_from_lwe hr hr' lwe
  obtain ⟨i₀,late⟩ := eventually_atTop.1
    ((hint.and shallow).and (Binary.split_from_lwe hr hr' lwe))
  refine ⟨c,max h₁ h₂,i₀,?_⟩
  rintro κ c₀ s a m β ⟨i,hi,scale⟩ z hz
  obtain ⟨⟨hintAt,shallowAt⟩,split⟩ := late i hi
  have w := scale z hz
  have hints : Hints (level ρ (4^i)) (max h₁ h₂*(i+1)) :=
    fun u β hu => hintAt u β ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans hu)
  have dz : 0 < z := by
    obtain ⟨_,_,_,_,room,_⟩ := w.identity
    exact room.2.2.1
  constructor
  · rw [Nat.cast_pow,Nat.cast_ofNat]
    exact shared s hc hints split w.identity
  · rw [Nat.cast_pow,Nat.cast_ofNat]
    exact shallowAt _ _ _ _ ((Nat.mul_le_mul_right _ (le_max_right _ _)).trans w.depth)
      (Nat.le_mul_of_pos_right _ dz) w.length w.level
  · exact hints _ _ (w.depth.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ dz))) w.hint w.level

end CompactFE.Arrays
