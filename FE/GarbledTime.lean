module
public import FE.NetTime
public import Shared.Complexity.PolyTime.Calculus.Matrix
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Uniform evaluation for point-and-permute tables. The pad is computed
on an active key alone. The evaluator never enumerates the key space. -/
noncomputable section
namespace CompactFE.GC
open Complexity Cryptography Pke.Garble
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
variable {α : Type} {e : α → Complexity.Tree} {n o k : α → ℕ}
    {Γ : α → Type} [∀ i, Fintype (Γ i)] [∀ i, Coded (Γ i)]
    {N : ∀ i, Pke.Net (Fin (n i)) (Fin (n i)) (Γ i) (Fin (o i))}
    {pad : ∀ i, Str (k i) → Pke.Garble.Pads (k i) (Γ i)}
    {v : ∀ i, Active (n i) (k i)}
    {G : ∀ i, Garbled (k i) (Γ i) (Fin (o i))}

abbrev PadTime (e : α → Complexity.Tree) (pad : ∀ i, Str (k i) → Pke.Garble.Pads (k i) (Γ i)) :=
  PTime (ext e fun i => Str (k i)) fun p => pad p.1 p.2

def next {n' o' k' : ℕ} {Γ' : Type} (N : Pke.Net (Fin n') (Fin n') Γ' (Fin o')) (pad : Str k' → Pke.Garble.Pads k' Γ')
    (v : Active n' k') (G : Garbled k' Γ' (Fin o')) (A : Γ' → Lbl k') (j : Γ') :=
  G.1 (activeRow N (fun i => (v i).1) A j) +
    activePad pad N (fun i => (v i).1) (fun i => pad (v i).2) A j

theorem round_time (hk : PTime e k) (hΓ : Listed e Γ)
    (hl : PTime e fun i => (N i).left) (hr : PTime e fun i => (N i).right)
    (hp : PadTime e pad) (hv : PTime e v) (hg : PTime e G)
    {A : ∀ i, Γ i → Lbl (k i)} (ha : PTime e A) :
    PTime e fun i => next (N i) (pad i) (v i) (G i) (A i) := by
  unfold PadTime at hp
  unfold next activePad activeRow
  polytime

theorem decode_time (ho : PTime e o) (hk : PTime e k) (hΓ : Listed e Γ)
    (hl : PTime e fun i => (N i).left) (hr : PTime e fun i => (N i).right)
    (hout : PTime e fun i => (N i).out) (hp : PadTime e pad) (hv : PTime e v) (hg : PTime e G) :
    PTime e fun i => decode (pad i) (N i) (G i) (v i) := by
  let T := fun i => Γ i → Lbl (k i)
  have st : PSpace e T := .arrow hΓ (.prod (.const F2) (.cube hk))
  have card : PTime e (fun i => Fintype.card (Γ i)) :=
    (PTime.natCard hΓ).congr (fun _ => Nat.card_eq_fintype_card.symm)
  have zero : PTime e (fun i => (0 : T i)) := by
    change PTime e (fun i (_ : Γ i) => ((0 : F2),fun _ : Fin (k i) => (0 : F2)))
    ptime
  have P : PadTime (ext e T) (fun p => pad p.1) :=
    hp.pull (fun z : Σ p : Σ i, T i, Str (k p.1) => ⟨z.1.1,z.2⟩)
      (PTree.self.fst.fst.node PTree.self.snd)
  have final : PTime e (fun i => (next (N i) (pad i) (v i) (G i))^[Fintype.card (Γ i)] 0) :=
    PTime.iterate (f := fun i => next (N i) (pad i) (v i) (G i)) st.bounded
      (round_time (N := fun p : Σ i, T i => N p.1) hk.weaken (hΓ.pull Sigma.fst ptree_ext)
        hl.weaken hr.weaken P hv.weaken hg.weaken PTime.var) card zero
  change PTime e (fun i j => ((next (N i) (pad i) (v i) (G i))^[Fintype.card (Γ i)] 0
    ((N i).out j)).1 + (G i).2 j)
  ptime

end CompactFE.GC
