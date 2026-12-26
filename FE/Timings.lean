module
public import FE.Dimensions
public import Shared.Complexity.PolyTime.Binary.Nat
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Uniform computations of both FE dimensions and of all underlying
seed lengths. The argument to the ceiling logarithm is handled in
binary throughout. -/
noncomputable section
namespace CompactFE.Machine
open Target Complexity Cryptography Filter
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2700000
variable {α : Type} {e : α → Complexity.Tree} {d : α → ℕ}

theorem dimension (u : ℕ) (h : PTime e d) (hd : ∀ i, 1 ≤ d i) :
    PTime e fun i => dim u (d i) := by
  have b : PBound e (fun i => dim u (d i)) :=
    (show PTime e (fun i => 4*(d i)^u) by ptime).pbound.of_le fun i => (dim_bounds _ (hd i)).2
  simp only [dim,Rat.cast_natCast,Real.rpow_natCast,← Nat.cast_pow,Nat.ceil_natCast] at b ⊢
  exact PTime.powNat (.const 4) (by ptime) b

@[ptime] theorem bits (h : PTime e d) : PTime e fun i => ell (d i) := by unfold ell; ptime
@[ptime] theorem count (h : PTime e d) : PTime e fun i => samples (d i) := by unfold samples; ptime

@[ptime] theorem seed_coins (h : PTime e d) : PTime e fun i => coins (d i) := by
  have H := (show PTime e (fun i => 2*(d i)^2+1) by ptime).btime.powNat (count h)
  exact ((BTime.const 2).clog H).addNat (by ptime)

@[ptime] theorem short (h : PTime e d) : PTime e fun i => shortSeed (d i) := by unfold shortSeed; ptime
@[ptime] theorem long (h : PTime e d) : PTime e fun i => longSeed (d i) := by unfold longSeed; ptime

theorem lengths (u : ℕ) (sel : Bool) :
    PolyTime (fun i : Index => (shortDim u i,longDim u sel i,a u i,b u i,k u sel i)) := by
  have hl : PTime enc (fun i : Index => i.1) := PTree.self.fst
  have hn : PTime enc (fun i : Index => i.2) := PTree.self.snd
  have S : PTime enc (fun i : Index => shortDim u i) :=
    dimension u (d := fun i : Index => Nat.clog 2 (i.1+2)) (by ptime)
      (fun i => Nat.clog_pos (by decide) (by omega))
  have L : PTime enc (fun i : Index => longDim u sel i) := by
    cases sel
    · exact dimension u (d := fun i : Index => i.1+i.2+2) (by ptime) (by intro i; dsimp -failIfUnchanged only; omega)
    · exact dimension u (d := fun i : Index => i.1+2) (by ptime) (by intro i; dsimp -failIfUnchanged only; omega)
  apply PTime.polyTime
  exact S.pair (L.pair ((short S).pair (((PTime.const 2).mulNat (short S)).pair (long L))))

end CompactFE.Machine
