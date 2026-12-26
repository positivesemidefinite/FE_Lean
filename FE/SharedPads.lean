module
public import FE.Shallow
public import LearningDnf.ManyKeys.Array
public import LearningDnf.ManyKeys.Garbling
public import LearningDnf.ManyKeys.HardInstances
public import LearningDnf.Encryption.PadsFromArray
public import ThreeXors.Paper.General.Translation.HypothesisOnStrings
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Appendix V. Use the many-key conversion on the single-piece
generator, with its hard-instance distribution derived from hints.
All size requirements here are inequalities in natural numbers. -/
noncomputable section
namespace CompactFE.Arrays
open ThreeXors ThreeXors.Paper LearningDnf LearningDnf.ManyKeys
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {q p N f μ C cost T L c u a b ℓ B h S τ Λ : ℕ} [NeZero q]

def Split (q p B : ℕ) [NeZero q] :=
  ∀ (A : Type) [Fintype A] (T f μ C cost S : ℕ),
      Fintype.card (Binary.Addr A T f) ≤ 2^(B/16) → S + cost + 2 + 1 ≤ B/4 →
      Modular.Identity p q T f μ C cost →
      Nonempty (SplitGenerator T f μ C Unit (Fin p) A S)

def Instances (c : ℕ) := ∀ u L L' : ℕ, ∀ (κ : Type) [Fintype κ], 0 < u →
  Fintype.card κ ≤ 2^u → Generic.HintIsHard u L' →
  L+2 ≤ L' → Nonempty (HardInstances κ ((2^u)^c) L)

structure Bounds (p N f T μ C cost L c u a b ℓ B h τ Λ : ℕ) : Prop where
  hint : 0 < u
  keys : p ≤ 2^u
  hintLower : h ≤ u
  hintUpper : 2*u ≤ B/16
  security : L + 55*ℓ + 12 + cost + 2 + 1 ≤ B/4
  address : 6*ℓ ≤ B/16
  two : 2 ≤ a
  nodes : (2^u)^c ≤ a
  pointers : p ≤ a
  terms : C ≤ a
  mono : ((2^u)^c * (p+1) + 1)^(T+2) ≤ a
  products : (T+2+μ+1)^T ≤ a
  tables : a^4 ≤ b
  views : 2^(T+2+μ) ≤ b
  moderate : b ≤ 2^ℓ
  columns : f*T + (N+N) ≤ ℓ
  rank : b^8 ≤ 2^(τ*f)
  cylinders : (a^4)^5 ≤ 2^Λ

def Hints (B h : ℕ) := ∀ u β : ℕ, h ≤ u → 2*u ≤ B/16 → β ≤ B/4 →
    HintIsHardAt (2^u) (2^β)

theorem array [NeZero T] (hard : Instances c) (hints : Hints B h)
    (split : Split q p B) (I : Modular.Identity p q T f μ C cost)
    (w : Bounds p N f T μ C cost L c u a b ℓ B h τ Λ) :
    HasArray N (T+T) f (2^(τ*f)) (2^Λ) L := by
  let L' := L + 55*ℓ + 12
  have hh := hints u (L'+2) w.hintLower w.hintUpper
    (by unfold L'; have := w.security; omega)
  obtain ⟨dist⟩ := hard u L' (L'+2) (Fin p) w.hint (by simpa using w.keys)
    hh.on_strings le_rfl
  have blocks : Fintype.card (Blocks T f) = 2^(f*T) := by simp [pow_mul]
  have few : Fintype.card (Blocks T f) ≤ 2^ℓ :=
    blocks.trans_le (Nat.pow_le_pow_right (by decide) ((Nat.le_add_right _ _).trans w.columns))
  have gens (A : Type) [Fintype A] (small : Fintype.card A ≤ (2^ℓ)^5) :
      Nonempty (SplitGenerator T f μ C Unit (Fin p) A L') := by
    refine split A T f μ C cost L' ?_ w.security I
    unfold Binary.Addr; rw [Fintype.card_prod]
    refine (Nat.mul_le_mul small few).trans ?_
    rw [← pow_succ,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by have := w.address; omega)
  have dig : 2^μ ≤ b := (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)).trans w.views
  have larger : a ≤ a^4 := Nat.le_self_pow (by decide) _
  have one : Fintype.card Unit ≤ a := by simpa using le_trans (by decide : 1 ≤ 2) w.two
  obtain ⟨Γ⟩ := exists_garbling (Rest := Blocks T f × Pke.V N × Pke.V N)
    (L := L + 22*ℓ + 4) (A := a) dist gens w.two w.nodes (by simpa using w.pointers)
    one w.terms (by simpa using w.mono) ((larger.trans w.tables).trans w.moderate)
    (dig.trans w.moderate) few (by
      rw [Fintype.card_prod,blocks]
      simpa [pow_add] using Nat.pow_le_pow_right (by decide : 0 < 2) w.columns)
    (by unfold L'; omega)
  have short : T+2+μ ≤ a :=
    (Nat.le_succ _).trans ((Nat.le_self_pow (NeZero.ne T) _).trans w.products)
  obtain ⟨Ω,Θ,random,parts⟩ := array_of_garbling (L := L) Γ gens (w.two.trans larger)
    (short.trans larger) (w.products.trans larger) (one.trans larger) (w.terms.trans larger)
    w.tables w.views dig w.moderate few ((Nat.le_add_left _ _).trans w.columns)
    le_rfl (by unfold L'; omega)
  exact ⟨Ω,Θ,random,fun ω => (parts ω).mono w.rank w.cylinders⟩
end CompactFE.Arrays
