module
public import FE.SamplerTime
public import FE.Generator
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Uniform evaluation of the public generator. The residue decoder is
determined uniquely by the prescribed little-endian bit representation. -/
noncomputable section
namespace CompactFE.Machine
open Complexity Cryptography Interval
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1500000
variable {α : Type} {e : α → Complexity.Tree} {d b : α → ℕ}

@[ptime] theorem binary_time (h : PTime e d) {x : ∀ i, ZMod (modulus (d i))}
    (hx : PTime e x) : PTime e fun i => CompactFE.binary (x i) := by
  unfold CompactFE.binary
  polytime

def readResidue (d : ℕ) : Str (ell d) → ZMod (modulus d) :=
  (Equiv.ofBijective _ (binary_bijective d)).symm

@[ptime] theorem residue_time (h : PTime e d) {x : ∀ i, Str (ell (d i))}
    (hx : PTime e x) : PTime e fun i => readResidue (d i) (x i) := by
  refine PTime.of_unique (p := fun i r => CompactFE.binary r = x i)
    (.zmod (modulus_time h)) (by polytime) ?_
  intro i r
  exact (Equiv.ofBijective _ (binary_bijective (d i))).apply_eq_iff_eq_symm_apply

theorem seed_time (h : PTime e d) {x : ∀ i, Str (shortSeed (d i))}
    (hx : PTime e x) : PTime e fun i => seedEquiv (d i) (x i) := by
  change PTime e (fun i =>
    ((fun j : Fin (d i) => readResidue (d i) fun k =>
      x i (finSumFinEquiv (.inl (finProdFinEquiv (j,k))))),
      fun k : Fin (coins (d i)) => x i (finSumFinEquiv (.inr k))))
  polytime

theorem raw_time (h : PTime e d) (hd : ∀ i, 0 < d i)
    {A : ∀ i, PublicMatrix (d i)} (hA : PTime e A)
    {x : ∀ i, Str (shortSeed (d i))} (hx : PTime e x) :
    PTime e fun i => raw (sampler (hd i)) (A i) (x i) := by
  have q := modulus_time h
  have s := seed_time h hx
  have err := sampler_time h hd s.snd
  have v := PTime.mulVec (.zmod q) (.zmod q) hA s.fst
  unfold raw
  polytime

theorem take_time (h : PTime e d) (hb : PTime e b)
    (bound : ∀ i, b i ≤ samples (d i)*ell (d i))
    {v : ∀ i, Reply (d i)} (hv : PTime e v) :
    PTime e fun i => takeReply (bound i) (v i) := by
  unfold takeReply serial
  polytime

theorem tag_time (h : PTime e d) (hd : ∀ i, 0 < d i) (hb : PTime e b)
    (bound : ∀ i, b i ≤ samples (d i)*ell (d i))
    {A : ∀ i, PublicMatrix (d i)} (hA : PTime e A)
    {x : ∀ i, Str (shortSeed (d i))} (hx : PTime e x) :
    PTime e fun i => generator (bound i) (sampler (hd i)) (A i) (x i) := by
  exact take_time h hb bound (raw_time h hd hA hx)

end CompactFE.Machine
