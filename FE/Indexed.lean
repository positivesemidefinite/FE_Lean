module
public import FE.Amplify
public import Shared.Complexity.Bits.Binary
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Address a single output bit of the local pad by a root-to-leaf
evaluation. The joint security proof uses every address at once. -/
noncomputable section
namespace CompactFE.Dynamic.Draw
open Complexity Cryptography Topology Stretch
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {d B H S c r : ℕ} {ε : ℝ}
variable (X : Type) [Bits X]

def depth := Nat.clog 2 (len X)
variable [Coded (Idx X)]
def path (i : Idx X) : List F2 := List.ofFn ((binEquiv (depth X))
  (Fin.castLE (Nat.le_pow_clog (by decide : 1 < 2) (len X)) (rank i)))

theorem path_length (i : Idx X) : (path X i).length = depth X := by simp [path]
theorem free (i j : Idx X) (h : path X i <+: path X j) : i = j := by
  have e := h.eq_of_length (by simp [path_length])
  unfold path at e
  exact rank_inj (Fin.castLE_injective _ ((binEquiv _).injective
    (List.ofFn_injective e)))

def splitLen (d : ℕ) := len (Str (longSeed d) × Str (longSeed d))
def indexWork (d : ℕ) := len X * (depth X * splitLen d)

variable [AddCommGroup X] [LinearBits X] [Finite X] (D : Draw d)
def indexed (j : Fin (longSeed d)) (k : Str (longSeed d)) : X :=
  randomBits X j (fun i => ggm (D.produce _) k (path X i))

omit [Finite X] in
theorem sample_proj (j : Fin (longSeed d)) : IsProj (randomBits X j) := by
  intro i
  simp only [randomBits,bit_bitsEquiv_symm]
  exact Or.inl ⟨⟨i,j,()⟩,rfl⟩

omit [Finite X] in
theorem indexed_cost (j : Fin (longSeed d))
    (h : HasCirc (D.produce (Str (longSeed d) × Str (longSeed d))) (splitLen d*c)) :
    LocalCirc (D.indexed X j) (depth X*(splitLen d*c)) := by
  intro i
  simp only [indexed,randomBits,bit_bitsEquiv_symm]
  have z := (IsProj.apply j).comp_circ (hasCirc_ggm_node h (path X i))
  rw [path_length] at z
  exact z

theorem indexed_secure (j : Fin (longSeed d)) (hg : Pseudorandom (law D.step) H ε)
    (hc : HasCirc D.step c) (room : B+r*c ≤ H) (h : splitLen d ≤ r)
    (hi : indexWork X d ≤ r) (cap : S+r*c ≤ B) :
    Pseudorandom (law (D.indexed X j)) S (r*ε) := by
  obtain ⟨tree,cost⟩ := D.produce_secure _ hg hc
    ((Nat.add_le_add_left (Nat.mul_le_mul_right c h) B).trans room) (le_refl (splitLen d))
  have hr : S + Fintype.card (Idx X)*(depth X*(splitLen d*c)) ≤ B := by
    rw [card_idx,← mul_assoc,← mul_assoc, mul_assoc (len X) (depth X)]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right c hi) S).trans cap
  have z := ggm_prefixFree (p := path X) tree cost (fun i => (path_length X i).le) (free X) hr
  have t := z.map_proj (sample_proj X j) (randomBits_uniform X j)
  refine Indist.mono t le_rfl ?_
  rw [card_idx,← mul_assoc,← mul_assoc,mul_assoc (len X : ℝ) (depth X : ℝ)]
  unfold indexWork at hi
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (Indist.nonneg hg)

end CompactFE.Dynamic.Draw
