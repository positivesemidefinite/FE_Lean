module
public import FE.HintFromLWE
public import ThreeXors.Paper.General.Translation.Shallow
public import Foundations.Program.Fold
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The shallow function used in Section 3.1. A weighted-sum branching
program reads one-hot residues. Repeated squaring of the program gives
a circuit of logarithmic multiplicative depth. -/
noncomputable section
namespace CompactFE.Weak
open Cryptography Complexity ThreeXors.Paper Binary
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {q p b W D : ℕ} [NeZero q]
abbrev Record (q p : ℕ) := Fin p → F2 → Fin q → F2
abbrev Point (q p : ℕ) := Str p × Record q p
def length (q p : ℕ) := p+p*(2*q)
def width (q p : ℕ) := (p*q)*q*11+1

def pack (q p : ℕ) : Small.Padding (Point q p) (length q p) :=
  Small.padding (by simp [Point,Record,Str,F2,length,ZMod.card])

def evaluate (q p : ℕ) [NeZero q] (z : Str p × Str (length q p)) :=
  let v := (pack q p).read z.2
  Modular.D (∑ i, Modular.residue (v.2 i (z.1 i + v.1 i)))

theorem eval_packed (k r : Str p) (y : Record q p) :
    evaluate q p (r,(pack q p).write (k+r,y)) = Modular.D (∑ i, Modular.residue (y i (k i))) := by
  unfold evaluate
  dsimp -failIfUnchanged only
  rw [(pack q p).left]
  simp only [Pi.add_apply]
  have h (i) : r i + (k i + r i) = k i := by
    rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  simp only [h]

open Pke.Split in
theorem program (q p : ℕ) [NeZero q] : Pke.HasProg (evaluate q p) (width q p) := by
  let X := Str p × Str (length q p)
  let v : X → Point q p := fun z => (pack q p).read z.2
  have pv : Pke.IsProj v := ((pack q p).readWire.comp IsProj.id.snd : IsProj v)
  let f := fun (a : Fin p × Fin q) (z : X) => (v z).2 a.1 (z.1 a.1 + (v z).1 a.1) a.2
  have cost (a : Fin p × Fin q) : Pke.HasProg (f a) 10 := by
    have hc (i : F2) : Pke.IsProj (fun z : X => (v z).2 a.1 i a.2) := by
      exact (Pke.IsProj.apply _).comp ((Pke.IsProj.apply _).comp ((Pke.IsProj.apply _).comp pv.snd))
    have r : Pke.IsProj (fun z : X => z.1 a.1) := (Pke.IsProj.apply _).comp (Pke.IsProj.id (α := Str p × Str (length q p))).fst
    have k : Pke.IsProj (fun z : X => (v z).1 a.1) := (Pke.IsProj.apply _).comp pv.fst
    have m := r.isAffine.hasProg.add k.isAffine.hasProg
    have t := ((m.add_const 1).mul (hc 0).isAffine.hasProg).add (m.mul (hc 1).isAffine.hasProg)
    apply t.congr
    intro z
    unfold f
    rcases Pke.F2.eq_zero_or_one (z.1 a.1 + (v z).1 a.1) with h|h <;>
      simp [h,CharTwo.add_self_eq_zero]
  have h := Pke.HasProg.weightedSum Finset.univ
    (fun a : Fin p × Fin q => (a.2.val : ZMod q)) (b := f) (fun a _ => cost a) Modular.D
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,ZMod.card] at h
  apply h.congr
  intro z
  simp only [evaluate,Finset.sum_filter,Fintype.sum_prod_type,f,v,Modular.residue]

theorem depth (size : width q p ≤ 2^D) (wide : (width q p + 1)^2 ≤ 2^W) :
    HasDepthAndWidth (evaluate q p) D (2^W) ∧ HasBranchingProgram (evaluate q p) (2^W) := by
  have h := program q p
  have le : width q p ≤ 2^W := (show width q p ≤ (width q p + 1)^2 by nlinarith).trans wide
  exact ⟨hasDepthAndWidth_of_hasTower ((Pke.Split.HasProg.hasTower h size).mono le_rfl wide),
    hasBranchingProgram_of_hasProg (h.mono le)⟩
end CompactFE.Weak
