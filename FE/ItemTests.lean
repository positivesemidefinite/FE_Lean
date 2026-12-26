module
public import FE.LocalWidth
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Compile both randomized continuations of the item switch from
deterministic circuits for printing an item and computing a literal.
The entire tuple uses one common assignment of the tested variables. -/
noncomputable section
namespace CompactFE.Topology
open Dynamic Cryptography Complexity
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {p k S H g c : ℕ} {I V J L Y : Type}
variable [Fintype V] [Fintype J] [Bits L]
variable (A : Layout p k I V J L Y) (P : ∀ j, Printed (A.item j))

theorem fixed_tests {X Z Ω : Type} [Bits X] [Bits Z] [Finite Ω] [Nonempty Ω]
    (F : Ω → X → Z) (cost : ∀ r, HasCirc (F r) g) (room : S+g ≤ H) :
    Processing S H (fun x => law fun r => F r x) := by
  intro d hd
  let T (r : Ω) : {e : X → F2 // HasCirc e H} := ⟨_,(hd.comp (cost r)).mono room⟩
  exact ⟨law T,fun _ => rfl⟩

abbrev Data (V J L : Type) (p k : ℕ) := Punctures V p k × (J → L)

theorem Layout.processing {Ω : J → Type} [∀ j, Finite (Ω j)] [∀ j, Nonempty (Ω j)]
    (print : ∀ j, State I V J L p k → Ω j → Str (P j).width)
    (lawPrint : ∀ j z, (P j).issue z = law (print j z))
    (small : ∀ j i i' d t r,
      HasCirc (fun x : Data V J L p k => print j (i,i',d,.inr (t,x)) r) g)
    (lit : ∀ i t, HasCirc (A.literal i t) c)
    (room : S + (Fintype.card J*g+c) ≤ H) : A.Costs P S H := by
  let draw (i i' : I) (d : ℕ) (t : Str p) (r : ∀ j, Ω j) (x : Data V J L p k) :=
    fun j => print j (i,i',d,.inr (t,x)) (r j)
  have size (i i' : I) (d : ℕ) (t : Str p) (r : ∀ j, Ω j) :
      HasCirc (draw i i' d t r) (Fintype.card J*g) :=
    HasCirc.pi_const fun j => small j i i' d t (r j)
  have eq (i i' : I) (d : ℕ) (t : Str p) (w : Punctures V p k) (y : J → L) :
      A.insert P i i' d t w y = law fun r => draw i i' d t r (w,y) := by
    unfold insert issue draw
    simp only [lawPrint, law_pi_eq_pi]
  constructor
  · intro i i' d t a
    have e : A.place P i i' d t a = fun w => law fun r => draw i i' d t r (w.1,A.literal a t w.2) :=
      funext fun w => eq _ _ _ _ _ _
    rw [e]
    apply fixed_tests (fun r (w : Punctures V p k × Root V k) => draw i i' d t r (w.1,A.literal a t w.2)) _ room
    intro r
    exact ((size _ _ _ _ r).comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk
      ((lit a t).comp_proj IsProj.id.snd))).mono (by omega)
  · intro i i' d t w
    rw [funext (eq i i' d t w)]
    exact fixed_tests (fun r y => draw i i' d t r (w,y))
      (fun r => (size _ _ _ _ r).comp_proj ((IsProj.const w).prodMk IsProj.id)) (by omega)

end CompactFE.Topology

namespace CompactFE.Dynamic
open Topology Complexity Cryptography Small
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3500000
variable {κ c₀ a₀ p b : ℕ} {I X Y : Type}
def Job.fixed {run : I → X → Y} (J : Job κ c₀ run) (O : Obf κ c₀ a₀)
    (i : I) (w : Package J.p a₀) :=
  (ordered (X := Package J.p a₀) le_rfl).write (w.1,(O J.p w.1).obf (J.compile.code i,w.2))

namespace Extension
variable {run : I → Str p → Y} (E : Extension κ c₀ run) (O : Obf κ c₀ a₀)
abbrev Data := Topology.Data (Idx (AnyInput.TapeFor E.f (longSeed E.d)))
  (Idx (Message E.f (longSeed E.d))) F2 p (longSeed E.d)
def PerItem (b : ℕ) :=
  ∀ j i i' d t r, HasCirc (fun x : E.Data =>
    (E.jobs j).fixed O (i,i',d,.inr (t,x)) r) (2^(4*b))
def LiteralCost (b : ℕ) :=
  ∀ i t, HasCirc (E.layout.literal i t) (2^(4*b))

theorem processing (hb : 1 ≤ b) (count : E.count ≤ 2^b)
    (item : E.PerItem O b) (lit : E.LiteralCost b) :
    E.layout.Costs (E.items O) (2^(6*b)) (2^(10*b)) := by
  refine Layout.processing E.layout (E.items O) (fun j => (E.jobs j).fixed O)
    (fun j z => rfl) item lit ?_
  have h : Arrays.Le E.count b := count
  exact ((Arrays.Le.pow2 (6*b)).add
    ((h.mul (Arrays.Le.pow2 (4*b))).add (Arrays.Le.pow2 (4*b)))).mono (by omega)

end Extension
end CompactFE.Dynamic
