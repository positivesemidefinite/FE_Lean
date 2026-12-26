module
public import FE.LocalExtract
@[expose] public section
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CompactFE.Topology.Local
open Complexity Cryptography Machine Dynamic AnyInput Stretch
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2600000
variable {p n k d l : ℕ} {Γ : Type} [Fintype Γ] [Coded Γ]
open Pke.Garble
variable (D : Draw d) (j : Fin (longSeed d)) (x : Str p)
    (r : Roots n (longSeed d) Γ)

def tape : GC.Randomness n (longSeed d) Γ :=
  randomBits _ j (fun v => leaf (D.produce _) id (r v) x)

omit [Coded Γ] in
theorem at_bit (v : Idx (GC.Randomness n (longSeed d) Γ)) :
    bit v (tape D j x r) = follow D j (r v) x :=
  bit_bitsEquiv_symm v _

theorem at_input (i : Fin n) : expand D j x (select r i) =
    ((tape D j x r).1.1 i,(tape D j x r).1.2 i) := by
  apply Prod.ext
  · exact (at_bit D j x r (.inl (.inl ⟨i,()⟩))).symm
  · funext b a
    exact (at_bit D j x r (.inl (.inr ⟨i,b,a,()⟩))).symm

theorem at_gate (i : Γ) : expand D j x (gate r i) = (tape D j x r).2 i := by
  apply Prod.ext
  · exact (at_bit D j x r (.inr ⟨i,.inl ()⟩)).symm
  · funext b a
    exact (at_bit D j x r (.inr ⟨i,.inr ⟨b,a,()⟩⟩)).symm

theorem at_previous (i : Fin n ⊕ Γ) : expand D j x (previous r i) =
    i.elim (fun h => ((0:F2),(tape D j x r).1.2 h)) ((tape D j x r).2) := by
  cases i with
  | inl h =>
    have e := congrArg Prod.snd (at_input D j x r h)
    exact Prod.ext rfl e
  | inr h => exact at_gate D j x r h

theorem at_block (ρ : Pke.Garble.Row Γ) (s : F2) (z : Str (longSeed d)) :
    block D j z (addresses ρ s) =
      D.indexed (Pke.Garble.Pads (longSeed d) Γ) j z (ρ,s) := by
  apply (bitsEquiv _).injective
  funext i
  let P := Pke.Garble.Pads (longSeed d) Γ
  let a : Idx P := ⟨(ρ,s),i⟩
  have H := bit_bitsEquiv_symm (β := P) a
    (fun q => ggm (D.produce _) z (Draw.path P q) j)
  exact (bit_bitsEquiv_symm (β := Lbl (longSeed d)) i
    (fun b => follow D j z (addresses ρ s b))).trans H.symm

end CompactFE.Topology.Local
