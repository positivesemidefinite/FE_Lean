module
public import FE.ScaleProof
public import FE.Lookup
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Plug the explicit one-bit identity into the array reduction.
Every condition on the two obfuscator scales in this file is arithmetic. -/
noncomputable section
namespace CompactFE.Arrays
open ThreeXors ThreeXors.Paper LearningDnf LearningDnf.ManyKeys Filter
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 4200000
variable {κ c₀ z L c d p B h a m β i₀ : ℕ} {ρ : ℝ}

def TableSizes (s : Setting κ c₀) (d p z L c B h i₀ : ℕ) :=
  let N := s.U*z
  8*(2^s.j*(2^s.j*z)) ≤ N ∧
  ∃ x ≥ i₀, ∃ j r τ Λ,
    let T := Modular.teams x j r d
    let t := Modular.blocks x j r
    Generic.Room κ s.j z N (T+T) τ Λ ∧
    ∀ f, z ≤ f → f ≤ 2*N →
      Modular.Fits x j r d p f ∧ ∃ u a b ℓ,
        Bounds p N f T (Modular.digestSize x j r d f)
          (2^d * Modular.terms (2^d) t d) (Modular.localCost (2^d) p f t d)
          (L+2^s.j*z) c u a b ℓ B h τ Λ

structure Arithmetic (s : Setting κ c₀) (d p z L c B h i₀ : ℕ) : Prop where
  tables : TableSizes s d p z L c B h i₀
  level : L ≤ B/4
  length : 4*(s.U*z)+3 ≤ B/16
  depth : h ≤ s.W
  hint : 2*((s.W+1)*z) ≤ B/16

def Sizes (ρ : ℝ) (c h i₀ : ℕ) (s : Setting κ c₀) (a m β : ℕ) :=
  ∃ i ≥ i₀, ∀ z ∈ [m, s.U*m],
    Arithmetic s (ell (4^i)) (samples (4^i)-1) z (a*(β+s.U^2*m)) c (level ρ (4^i)) (h*(i+1)) i₀

theorem from_arithmetic (hr : 0 < ρ) (hr' : ρ < 1) (lwe : Assumption21 ρ) :
    ∃ c h i₀ : ℕ, ∀ {κ c₀ : ℕ} (s : Setting κ c₀) (a m β : ℕ),
      Sizes ρ c h i₀ s a m β → s.HypothesisFor a m β := by
  obtain ⟨c,h,i₀,hard⟩ := enough hr hr' lwe
  obtain ⟨x₀,lookup⟩ := eventually_atTop.1 Modular.identity
  refine ⟨c,h,max i₀ x₀,?_⟩
  rintro κ c₀ s a m β ⟨i,hi,atScale⟩
  apply hard
  refine ⟨i,(le_max_left _ _).trans hi,fun z hz => ?_⟩
  have v := atScale z hz
  refine ⟨?_,v.level,v.length,v.depth,v.hint⟩
  obtain ⟨few,x,hx,j,r,τ,Λ,room,all⟩ := v.tables
  refine ⟨few,_,τ,Λ,room,fun f lo up => ?_⟩
  obtain ⟨fits,u,a',b,ℓ,w⟩ := all f lo up
  exact ⟨_,_,_,u,a',b,ℓ,lookup x ((le_max_right _ _).trans hx) j r _ _ _ fits,w⟩

end CompactFE.Arrays
