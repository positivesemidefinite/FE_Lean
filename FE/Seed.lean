module
public import FE.Printing
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A short public program returns a leaf and a validity bit. Public
expansion then forms the same rows as the original sender. This keeps
the circuit being obfuscated independent of n at the selective scale. -/
noncomputable section
namespace CompactFE.Dynamic.Core
open Complexity Cryptography
open scoped Classical
set_option synthInstance.maxSize 16384
variable {n a b k l S : ℕ} {M : Type} {η ε : ℝ} (C : Core n a b k l M)

def seed : Small.SendData M b k → Str a → Lbl k
  | (m,.inl r) => fun σ => (1,leaf C.G id r (C.tag m σ))
  | (m,.inr p) => fun σ =>
    if C.tag m σ = p.1 0 then 0 else (1,off C.G id p (C.tag m σ))

def reveal (z : Lbl k) : Rows n k := if z.1 = 1 then outer (C.R z.2) else 0

theorem reveal_seed (i : Small.SendData M b k) (x : Str a) :
    C.reveal (C.seed i x) = C.sender i x := by
  rcases i with ⟨m,r|p⟩
  · simp [reveal,seed,sender,leaf]
  · simp only [seed,sender,cutSend]
    split <;> simp [reveal,off]

theorem seed_eq (m : M) (r : Str k) (t : Str b) (h : t ∉ Set.range (C.tag m)) :
    C.seed (m,.inl r) = C.seed (m,.inr (cut C.G r t)) := by
  funext σ
  have ne : C.tag m σ ≠ t := fun e => h ⟨σ,e⟩
  simp only [seed,if_neg (show C.tag m σ ≠ (cut C.G r t).1 0 from ne),
    off_cut _ _ _ ne.symm]

def publish (P : Printed C.seed) : Printed C.sender where
  width := P.width
  issue := P.issue
  eval z x := C.reveal (P.eval z x)

theorem publish_correct {P : Printed C.seed} (h : P.Correct η) :
    (C.publish P).Correct η := by
  intro i
  apply le_trans _ (h i)
  apply Law.pr_mono
  intro z bad good
  apply bad
  intro x
  exact (congrArg C.reveal (good x)).trans (C.reveal_seed i x)

theorem publish_private {P : Printed C.seed} (h : P.Private S ε) :
    C.OffImage (C.publish P) S ε :=
  fun m r t free => h _ _ (C.seed_eq m r t free)

end CompactFE.Dynamic.Core
