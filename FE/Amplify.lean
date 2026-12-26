module
public import FE.Threshold
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A bit-string publisher for any topology, followed by its
instantiation with the actual garbling and the puncturable GGM tree. -/
noncomputable section
namespace CompactFE.Topology
open Dynamic Cryptography Complexity AnyInput
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {n p k S H B c : ℕ} {I V J L Y : Type} {δ ε η ζ : ℝ}

namespace Layout
variable [Fintype V] [Fintype J] [Coded J] (A : Layout p k I V J L Y) (P : ∀ j, Printed (A.item j))
def print : Printed A.run where
  width := len (A.Listing P)
  issue i := (A.real P i i 0).map (Small.ordered (X := A.Listing P) le_rfl).write
  eval s := A.eval P ((Small.ordered (X := A.Listing P) le_rfl).read s)

theorem correct_print (small : ∀ j, (P j).Correct η) :
    (A.print P).Correct (Fintype.card J*η) := by
  intro i
  simp only [print,Law.pr_map]
  apply le_trans _ (A.correct P small i)
  apply Law.pr_mono
  intro z bad good
  apply bad
  rw [Small.Padding.left]
  exact good

def loss (p v j : ℕ) (ε ζ δ : ℝ) :=
  let e := (j:ℝ)*ε
  let a := e + v*ζ
  e + (2:ℝ)^p*(a + δ + a) + e

theorem private_print [Bits L] (cost : A.Costs P S H) (small : ∀ j, (P j).Private S ε)
    (tree : ∀ t : Str p, Omitted A.G id t H ζ)
    (garble : ∀ i i' : I, ∀ t, A.run i t = A.run i' t →
      Indist H δ (A.literalLaw i t) (A.literalLaw i' t)) :
    (A.print P).Private S (loss p (Fintype.card V) (Fintype.card J) ε ζ δ) :=
  fun i i' eq => (A.privacy P cost small tree garble i i' eq).map_proj
    (Small.ordered (X := A.Listing P) le_rfl).writeWire
end Layout

/-- One root per random bit. The same root is used by every item needing
that bit. This costs a polynomial factor in the local security parameter. -/
def randomBits (X : Type) [Bits X] [AddCommGroup X] [LinearBits X] (j : Fin k)
    (r : Root (Idx X) k) : X := (bitsEquiv X).symm fun a => r a j

theorem randomBits_uniform (X : Type) [Bits X] [AddCommGroup X] [LinearBits X] [Finite X]
    (j : Fin k) : law (randomBits X j) = unif X := by
  have h : law (fun r : Root (Idx X) k => fun a => r a j) = unif (Idx X → F2) := by
    rw [law_pi_eq_pi (fun _ : Idx X => fun z : Str k => z j),unif_pi (fun _ : Idx X => F2)]
    exact congrArg Law.pi (funext fun _ => law_apply (K := fun _ : Fin k => F2) j)
  exact (law_comp h _).trans (law_bijective (bitsEquiv X).symm.bijective)

abbrev Message (f : Query n) (k : ℕ) := SheetFor f k × Active n k
variable (G : Str k → Str k × Str k) (order : Str p ≃ Fin (2^p)) (j : Fin k)
  (f : Query n) (pad : PadFor f k) (input : I → Str p → Str n)

def circuit : Layout p k I (Idx (TapeFor f k)) (Idx (Message f k)) F2 (Str f.1) where
  G := G
  order := order
  run i t := f.2.run (input i t)
  literal i t r :=
    let z := AnyInput.encode f pad (randomBits _ j r)
    bits (z.1,chooseRows z.2 (input i t))
  decode y :=
    let z := (bitsEquiv (Message f k)).symm y
    AnyInput.decode f pad z.1 z.2
  exact i t r := by
    dsimp -failIfUnchanged only
    rw [show ∀ x : Message f k, (bitsEquiv (Message f k)).symm (bits x) = x
      from (bitsEquiv (Message f k)).symm_apply_apply]
    exact AnyInput.correct f pad _ _

theorem literal_privacy (h : Pseudorandom (law pad) B ε) (room : H + (2*H+1)*2 ≤ B)
    (i : I) (t : Str p) :
    Indist H (Concrete.tableLoss (n+2) f.1 f.2.1 ε)
      ((circuit G order j f pad input).literalLaw i t)
      ((AnyInput.simulate f pad (f.2.run (input i t))).map bits) := by
  let g := fun ω : TapeFor f k =>
    let z := AnyInput.encode f pad ω
    (z.1,chooseRows z.2 (input i t))
  have eq : (circuit G order j f pad input).literalLaw i t =
      (law g).map bits := (law_comp (randomBits_uniform (TapeFor f k) j) (fun x => bits (g x)))
  rw [eq]
  exact (AnyInput.privacy f pad (input i t) h room).map_proj (by
    apply IsProj.pi; intro a; exact IsProj.id.bit a)

theorem hidden (hg : Pseudorandom (law G) B ζ) (cost : HasCirc G c)
    (room : H + 1*c + (1*p + 1)*(p*c) ≤ B) (t : Str p) :
    Omitted G id t H (Concrete.missingLoss p ζ) := by
  have h : Pseudorandom (law (id : Str k → Str k)) B ζ :=
    Indist.mono (Indist.of_eq law_id) le_rfl (Indist.nonneg hg)
  exact omitted G id t hg h cost IsProj.id.hasCirc room
end CompactFE.Topology
