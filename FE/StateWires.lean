module
public import FE.OrderedWires
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Initial state wiring for the long generator. Each residue is decoded
from its own block using the inverse of the bit map of the experiment. -/
noncomputable section
namespace CompactFE.Stretch
open Complexity Cryptography
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1200000

abbrev Blocks (d : ℕ) := (Fin (samples d) → Fin d → Str (ell d)) × Str (shortSeed d)

theorem blocks_size (d : ℕ) : len (Blocks d) ≤ longSeed d := by
  simp [Blocks,Str,longSeed,mul_assoc]

def convertBlocks (d : ℕ) (x : Blocks d) : State d :=
  ((fun i j => (Equiv.ofBijective _ (binary_bijective d)).symm (x.1 i j)), x.2)

theorem convert_bijective (d : ℕ) : Function.Bijective (convertBlocks d) := by
  let f (z : State d) : Blocks d := (fun i j => binary (z.1 i j),z.2)
  have g : Function.LeftInverse f (convertBlocks d) := by
    intro x; refine Prod.ext ?_ rfl
    funext i j
    exact (Equiv.ofBijective _ (binary_bijective d)).apply_symm_apply _
  have h : Function.RightInverse f (convertBlocks d) := by
    intro z; refine Prod.ext ?_ rfl
    funext i j
    exact (Equiv.ofBijective _ (binary_bijective d)).symm_apply_apply _
  exact ⟨g.injective,h.surjective⟩

theorem convert_proj (d : ℕ) : IsProj (convertBlocks d) := by
  rintro (⟨i,j,k⟩|⟨i,_⟩)
  · let h : Fin (ell d) :=
      ⟨k.val,lt_of_lt_of_eq k.isLt (show Nat.clog 2 (2 ^ ell d) = ell d from Nat.clog_pow _ _ (by decide))⟩
    refine Or.inl ⟨.inl ⟨i,j,h,()⟩,?_⟩
    funext x
    exact (congrFun ((Equiv.ofBijective _ (binary_bijective d)).apply_symm_apply (x.1 i j)) h).symm
  · exact Or.inl ⟨.inr ⟨i,()⟩,rfl⟩

def start (d : ℕ) (x : Str (longSeed d)) := convertBlocks d (readWires _ (blocks_size d) x)

theorem start_proj (d : ℕ) : IsProj (start d) :=
  (convert_proj d).comp (wires_proj _ (blocks_size d))

theorem start_uniform (d : ℕ) : law (start d) = unif _ :=
  (law_comp (wires_uniform _ (blocks_size d)) _).trans (law_bijective (convert_bijective d))

end CompactFE.Stretch
