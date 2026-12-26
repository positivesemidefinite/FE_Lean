module
public import FE.ResidueTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A single machine for all dimensions, with the integer weights on
its input tape. No accuracy or size promises are required to run it. -/
noncomputable section
namespace CompactFE.Machine
open Complexity Interval Cryptography
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2700000

abbrev Weights (d : ℕ) := ZMod (modulus d) → Word

def boundedDraw (d : ℕ) (z : Weights d × Str (coins d)) :=
  draw d (fun i => ⟨min (z.1 i).val (den d)⟩) z.2

theorem sampler_machine : Efficient boundedDraw := by
  let A := Σ d : ℕ, Weights d × Str (coins d)
  have D : PTime enc (fun z : A => z.1) := PTree.self.fst
  have H : PTime enc (fun z : A => z.2.1) := PTree.self.snd.fst
  have X : PTime enc (fun z : A => z.2.2) := PTree.self.snd.snd
  have M : BTime enc (fun z : A => den z.1) :=
    (((BTime.const 2).powNat (seed_coins D)).mulNat (.const 2)).mulNat (show PTime enc (fun z : A => 2*z.1^2) by ptime).btime
  have W : PTime enc (fun z : A => fun i => (⟨min (z.2.1 i).val (den z.1)⟩ : Word)) :=
    PTime.lam (.zmod (modulus_time D)) (BTime.minNat
      (show BTime (ext enc (fun z : A => ZMod (modulus z.1))) (fun p => (p.1.2.1 p.2).val) from H.unlam)
      (PTime.weaken M))
  exact (draw_time D X W (fun _ _ => min_le_right _ _)).polyTime

theorem sampler_accuracy {d : ℕ} (h : 0 < d) :
    Close (samplingLoss d)
      (law fun x => boundedDraw d (fun i => ⟨ticks h i⟩,x))
      ((errors d h).iid (Fin (samples d))) := by
  have upper (r : ZMod (modulus d)) : ticks h r ≤ den d :=
    Approx.table_le h _ _
  simp only [boundedDraw,min_eq_left (upper _)]
  exact canonical_good h

end CompactFE.Machine
