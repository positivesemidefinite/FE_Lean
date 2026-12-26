module
public import FE.IndexedTime
public import FE.GarbleTime
public import FE.ItemCircuit
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Sufficient information for a single literal bit. The size of an
address is logarithmic in the size of the outer gate list. -/
noncomputable section
namespace CompactFE.Topology.Local
open Complexity Cryptography Machine Dynamic AnyInput Stretch
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2600000
variable {p n k d l : ℕ} {Γ : Type} [Fintype Γ] [Coded Γ]

abbrev Source (k : ℕ) := F2 ⊕ Str k
abbrev Keys (k : ℕ) := F2 → Fin k → Str k
abbrev Node (k : ℕ) := Source k × Keys k
abbrev Wire (p : ℕ) := F2 ⊕ Fin p
abbrev Address (k l : ℕ) := Idx (Lbl k) → Str l
abbrev Row (k l : ℕ) := (F2 × F2) × Node k × Node k × Node k ×
  (F2 → F2 → Source k) × (F2 → Address k l)
abbrev Piece (p k l : ℕ) := (Row k l × Idx (Lbl k)) ⊕ Source k ⊕
  ((Wire p × Node k) × Idx (Lbl k))

variable (D : Draw d) (j : Fin (longSeed d)) (x : Str p)

def follow (r : Str (longSeed d)) (t : Str l) :=
  ggm (D.produce (Str (longSeed d) × Str (longSeed d))) r (List.ofFn t) j

def fetch (r : Source (longSeed d)) := r.elim id fun z => follow D j z x

def expand (v : Node (longSeed d)) : F2 × (F2 → Str (longSeed d)) :=
  (fetch D j x v.1,fun b i => follow D j (v.2 b i) x)

def block (r : Str (longSeed d)) (a : Address (longSeed d) l) : Lbl (longSeed d) :=
  (bitsEquiv _).symm fun i => follow D j r (a i)

def encrypted (v : Row (longSeed d) l) : Lbl (longSeed d) :=
  let L := expand D j x v.2.1
  let R := expand D j x v.2.2.1
  let O := expand D j x v.2.2.2.1
  let a := v.1.1 + L.1
  let b := v.1.2 + R.1
  let z := fetch D j x (v.2.2.2.2.1 a b)
  (O.1 + z,O.2 z) + block D j (L.2 a) (v.2.2.2.2.2 0) + block D j (R.2 b) (v.2.2.2.2.2 1)

def active (v : Wire p × Node (longSeed d)) : Lbl (longSeed d) :=
  let z := expand D j x v.2
  let b := v.1.elim id x + z.1
  (b,z.2 b)

def eval (v : Piece p (longSeed d) l) : F2 :=
  v.elim (fun q => bits (encrypted D j x q.1) q.2)
    (Sum.elim (fetch D j x) (fun q => bits (active D j x q.1) q.2))

end CompactFE.Topology.Local
