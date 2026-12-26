module
public import FE.MassTime
public import FE.DyadicMachine
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! No table on the input tape. Uniform generation applies to the actual
sampler used by shortDraw, longDraw and the two local scales. -/
noncomputable section
namespace CompactFE.Machine
open Complexity Interval Cryptography
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1700000
variable {α : Type} {e : α → Complexity.Tree} {d : α → ℕ}

theorem den_time (h : PTime e d) : BTime e fun i => den (d i) :=
  (((BTime.const 2).powNat (seed_coins h)).mulNat (.const 2)).mulNat
    (show PTime e (fun i => 2*(d i)^2) by ptime).btime

def weights (d : ℕ) : Weights d := fun r => ⟨Approx.table d (den d) r⟩

theorem weights_time (h : PTime e d) : PTime e fun i => weights (d i) := by
  have q := modulus_time h
  exact PTime.lam (.zmod q)
    (Approx.table_time h.weaken q.weaken (PTime.weaken (den_time h)) PTime.var)

theorem sampler_time (h : PTime e d) (hd : ∀ i, 0 < d i)
    {x : ∀ i, Str (coins (d i))} (hx : PTime e x) :
    PTime e fun i => sampler (hd i) (x i) :=
  draw_time h hx (weights_time h) (fun i => Approx.table_le (hd i) _)

theorem sampler_uniform : Efficient (fun d : ℕ => sampler (Nat.succ_pos d)) := by
  let A := Σ d : ℕ, Str (coins (d+1))
  have D : PTime enc (fun z : A => z.1) := PTree.self.fst
  exact (sampler_time (D.addNat (.const 1)) (fun z => Nat.succ_pos z.1)
    (x := fun z => z.2) PTree.self.snd).polyTime

end CompactFE.Machine
