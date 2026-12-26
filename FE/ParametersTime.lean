module
public import FE.PickTime
public import FE.Length
public import FE.KeyTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The price, parameters and actual publication length are computable
for each expanded job. Exponential outputs are materialized only after
the bound for the selected scale has been established. -/
noncomputable section
namespace CompactFE.Machine
open Target Complexity Cryptography Dynamic Dynamic.Construction Topology ThreeXors.Paper
open Interval
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2200000
variable {α : Type} {e : α → Complexity.Tree} {d : α → ℕ} {u κ c₀ a₀ : ℕ} {ρ : ℝ}

theorem raw_gates_time (h : PTime e d) :
    PTime e (fun i => rawGates (d i)) := by
  unfold rawGates sampleGates scanStep precision mulGates subGates addGates Binary.work Binary.gate
  ptime

theorem price_time (u : ℕ) (h : PTime e d) (hd : ∀ i, 1 ≤ d i) :
    PTime e (fun i => priceAt u (d i)) := by
  have B := dimension u h hd
  have P := ((PTime.const 2).mulNat h |>.addNat (.const 2)).powConst (Topology.Local.Input.degree u)
  have R := raw_gates_time B
  have K := Machine.long B
  unfold priceAt itemPrice bodyPrice GC.price roots walk searchPrice
  dsimp only [walk]
  simp only [Draw.splitLen,Str,len_prod,len_fun,Fintype.card_fin,len_F2,mul_one]
  ptime

variable {p : α → Index} {P : α → ObfuscatorParameters κ c₀} {l : α → ℕ}

theorem parameter_time (hp : PTime e p) (hl : PTime e l)
    (sel : ∀ i, Dynamic.Selected (P i) (20*(2*a u (p i))))
    (width : ∀ i, (P i).l = l i) (cost : ∀ i, (P i).t = priceAt u (2*a u (p i))) :
    PTime e P := by
  have s := (dims hp u false).1
  have b : PTime e (fun i => 2*a u (p i)) := (PTime.const 2).mulNat (Machine.short s)
  have size := size_time ((PTime.const 20).mulNat b)
  have index := (PTime.const 100).mulNat ((unit_time ((PTime.const 20).mulNat b)).powConst 11)
  have T := price_time u b (fun i => by have h : 0 < a u (p i) := (shortDraw u _).bits; omega)
  change PTime e (fun i => ((P i).W,(P i).j,(P i).m,(P i).l,(P i).t))
  exact (size.congr fun i => (sel i).1).pair ((index.congr fun i => (sel i).2.1).pair
    ((size.congr fun i => (sel i).2.2).pair ((hl.congr width).pair (T.congr cost))))

theorem publication_time (hp : PTime e p) (a₀ : ℕ)
    (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ)
    (sel : ∀ i, Dynamic.Selected (P i) (20*(2*a u (p i)))) :
    PTime e fun i => (P i).length a₀ := by
  have s := (dims hp u false).1
  have b : PTime e (fun i => 20*(2*a u (p i))) := (PTime.const 20).mulNat
    ((PTime.const 2).mulNat (Machine.short s))
  have hs := size_time b
  have M : PTime e (fun i => (P i).m) := hs.congr fun i => (sel i).2.2
  have J : PTime e (fun i => 2^(P i).j) := (hs.powConst 100).congr fun i => by
    rw [(sel i).2.1,Arrays.index,mul_comm,pow_mul]
    rfl
  have U : PTime e (fun i => (P i).U) := J.powConst _
  have B : PBound e (fun i => (P i).length a₀) :=
    (polynomial (length_poly κ c₀ a₀ hr hr' hu) hp.fst).of_le fun i => (length_eq (sel i)).le
  exact PTime.powNat (.const 2) ((PTime.const a₀).mulNat ((U.powConst 2).mulNat M)) B

end CompactFE.Machine
