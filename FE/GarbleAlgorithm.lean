module
public import FE.DecodeAlgorithm
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Generating the garbled table and active labels is uniform once the
public network tables and the single-key pad evaluator are uniform. -/
noncomputable section
namespace CompactFE.GC
open Complexity Cryptography Pke.Garble
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1500000
variable {α : Type} {e : α → Complexity.Tree} {n o k : α → ℕ}
    {Γ : α → Type} [∀ i, Fintype (Γ i)] [∀ i, Coded (Γ i)]
    {N : ∀ i, Pke.Net (Fin (n i)) (Fin (n i)) (Γ i) (Fin (o i))}
    {pad : ∀ i, Str (k i) → Pke.Garble.Pads (k i) (Γ i)}
    {r : ∀ i, Randomness (n i) (k i) (Γ i)}

theorem encode_time (hn : PTime e n) (ho : PTime e o) (hk : PTime e k) (hΓ : Listed e Γ)
    (hl : PTime e fun i => (N i).left) (hr : PTime e fun i => (N i).right)
    (hout : PTime e fun i => (N i).out) (htable : PTime e fun i => (N i).table)
    (hp : PadTime e pad) (h : PTime e r) :
    PTime e fun i => encode (pad i) (N i) (r i) := by
  unfold PadTime at hp
  have H : Listed e (fun i => Pke.Garble.Row (Γ i)) := .prod hΓ (.const (F2 × F2))
  unfold encode garble row outer
  unfold id
  polytime

end CompactFE.GC
