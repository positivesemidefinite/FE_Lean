module
public import FE.Unpack
public import Shared.Complexity.PolyTime.Bits.Space
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Address a bit by its index in the canonical ordering of the positions.
The same address is used in the circuit, the distribution and the machine. -/
noncomputable section
namespace CompactFE.Stretch
open Complexity Cryptography
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1400000

def rank {I : Type} [Finite I] [Coded I] (i : I) : Fin (Nat.card I) :=
  ⟨(allOf I).idxOf i, by rw [← length_allOf]; exact List.idxOf_lt_length_iff.mpr (mem_allOf i)⟩

theorem rank_inj {I : Type} [Finite I] [Coded I] : Function.Injective (rank (I := I)) := by
  intro i j h
  have v : (allOf I).idxOf i = (allOf I).idxOf j := congrArg Fin.val h
  have k := List.getElem?_idxOf (mem_allOf i)
  rw [v,List.getElem?_idxOf (mem_allOf j)] at k
  exact Option.some.inj k.symm

@[ptime] theorem rank_time {α : Type} {e : α → Complexity.Tree} {I : α → Type}
    [∀ a, Finite (I a)] [∀ a, Coded (I a)] {i : ∀ a, I a} (h : Listed e I) (hi : PTime e i) :
    PTime e fun a => rank (i a) :=
  PTime.finMk (PTime.idxOf hi (PTime.allOf h))

section
variable (Y : Type) [Bits Y] [AddCommGroup Y] [LinearBits Y] [Coded (Idx Y)]
    {m : ℕ} (h : len Y ≤ m)

def readWires (h : len Y ≤ m) (x : Str m) : Y :=
  (bitsEquiv Y).symm fun i => x (Fin.castLE h (rank i))

theorem wires_proj : IsProj (readWires Y h) := by
  intro i
  simp only [readWires,bit_bitsEquiv_symm]
  exact Or.inl ⟨⟨Fin.castLE h (rank i),()⟩,rfl⟩

theorem wires_uniform [Finite Y] : law (readWires Y h) = unif _ := by
  let f (i : Idx Y) : Fin m := Fin.castLE h (rank i)
  have he : Function.Injective f := (Fin.castLE_injective h).comp rank_inj
  exact (law_comp (law_restrict he) (bitsEquiv Y).symm).trans
    (law_bijective (bitsEquiv Y).symm.bijective)

def selectBits (hm : 0 < m) (x : Fin (len Y) → Str m) :=
  readWires Y le_rfl (fun i => x i ⟨0,hm⟩)

theorem select_proj (hm : 0 < m) : IsProj (selectBits Y hm) :=
  (wires_proj Y le_rfl).comp (f := fun x : Fin (len Y) → Str m => fun i => x i ⟨0,hm⟩)
    (by fun_prop)

theorem select_uniform [Finite Y] (hm : 0 < m) : law (selectBits Y hm) = unif _ := by
  have hp : law (fun x : Str m => x ⟨0,hm⟩) = unif _ := by
    exact law_apply (K := fun _ : Fin m => F2) ⟨0,hm⟩
  have hx : law (fun x : Fin (len Y) → Str m => fun i => x i ⟨0,hm⟩) = unif _ := by
    rw [law_pi_eq_pi (fun _ : Fin (len Y) => fun x : Str m => x ⟨0,hm⟩),unif_pi]
    simp only [hp]
  exact (law_comp hx _).trans (wires_uniform Y le_rfl)
end

def halves (m : ℕ) := readWires (Str m × Str m) (m := 2*m) (by simp [Str,two_mul])

theorem halves_spec (m : ℕ) : IsProj (halves m) ∧ law (halves m) = unif _ :=
  ⟨wires_proj _ _,wires_uniform _ _⟩

end CompactFE.Stretch
