module
public import FE.Mixed
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Two public dummy coordinates supply distinct predecessors for the
network even at n = 0 or n = 1. Only their active labels are published.
The FE ciphertext still contains exactly n labels. -/
noncomputable section
namespace CompactFE.AnyInput
open Complexity Cryptography Concrete
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000
variable {n o k s B S : ℕ} {ζ : ℝ}

abbrev Sheet (n k o s : ℕ) := Table (n+2) k o s × Active 2 k
abbrev TapeFor (f : Query n) (k : ℕ) := Tape (n+2) k f.1 f.2.1
abbrev SheetFor (f : Query n) (k : ℕ) := Sheet n k f.1 f.2.1
abbrev PadFor (f : Query n) (k : ℕ) := Pad (n+2) k f.1 f.2.1
abbrev StreamFor (f : Query n) (k : ℕ) := Str k → TapeFor f k

def enlarge (C : Circuit n o s) : Circuit (n+2) o s :=
  C.rename (Fin.castAdd 2) id

def attach {X : Type} (x : Fin n → X) (v : Fin 2 → X) : Fin (n+2) → X :=
  fun i => Sum.elim x v (finSumFinEquiv.symm i)

@[simp] theorem attach_left {X : Type} (x : Fin n → X) (v : Fin 2 → X) (i : Fin n) :
    attach x v (Fin.castAdd 2 i) = x i := by
  change Sum.elim x v (finSumFinEquiv.symm (finSumFinEquiv (.inl i))) = _
  simp

@[simp] theorem attach_right {X : Type} (x : Fin n → X) (v : Fin 2 → X) (i : Fin 2) :
    attach x v (Fin.natAdd n i) = v i := by
  change Sum.elim x v (finSumFinEquiv.symm (finSumFinEquiv (.inr i))) = _
  simp

theorem attach_full {X : Type} (x : Fin (n+2) → X) :
    attach (fun i => x (Fin.castAdd 2 i)) (fun j => x (Fin.natAdd n j)) = x := by
  funext i
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl i => exact attach_left _ _ i
  | inr i => exact attach_right _ _ i

theorem enlarge_correct (C : Circuit n o s) (x : Str n) :
    (enlarge C).run (attach x 0) = C.run x := by
  simp [enlarge,Gates.run_rename]

def shorten (z : Literal (n+2) k (Table (n+2) k o s)) : Literal n k (Sheet n k o s) :=
  ((z.1,fun j => z.2 (Fin.natAdd n j) 0),fun i => z.2 (Fin.castAdd 2 i))

def wires (z : Table (n+2) k o s × Active (n+2) k) : Sheet n k o s × Active n k :=
  ((z.1,fun j => z.2 (Fin.natAdd n j)),fun i => z.2 (Fin.castAdd 2 i))

theorem wire_cost : IsProj (wires (n := n) (o := o) (s := s) (k := k)) := by
  unfold wires
  fun_prop

theorem selected (z : Literal (n+2) k (Table (n+2) k o s)) (x : Str n) :
    ((shorten z).1,chooseRows (shorten z).2 x) = wires (z.1,chooseRows z.2 (attach x 0)) := by
  simp [shorten,chooseRows,wires]; rfl

variable (f : Query n) (pad : PadFor f k)
def network := net (n := n+2) (by omega) (enlarge f.2.2)
def encode (ω : TapeFor f k) := shorten (GC.encode pad (network f) ω)
def decode (z : SheetFor f k) (v : Active n k) :=
  GC.decode pad (network f) z.1 (attach v z.2)
def simulate (out : Str f.1) :=
  (law (GC.fake pad (network f) out)).map wires

theorem correct (ω : TapeFor f k) (x : Str n) :
    decode f pad (encode f pad ω).1 (chooseRows (encode f pad ω).2 x) = f.2.run x := by
  let z := GC.encode pad (network f) ω
  let read := fun w : SheetFor f k × Active n k => decode f pad w.1 w.2
  change read ((shorten z).1,chooseRows (shorten z).2 x) = _
  rw [selected]
  simp only [read,decode,wires,attach_full]
  exact (GC.correct pad (network f) (enlarge f.2.2).run
    (GC.explicit_correct (enlarge f.2.2) (by omega)) ω (attach x 0)).trans
    (enlarge_correct _ x)

theorem privacy (x : Str n) (h : Pseudorandom (law pad) B ζ)
    (room : S + (2*S+1)*2 ≤ B) :
    Indist S (tableLoss (n+2) f.1 f.2.1 ζ)
      (law fun ω => ((encode f pad ω).1,chooseRows (encode f pad ω).2 x))
      (simulate f pad (f.2.run x)) := by
  have p := GC.privacy pad (network f) (enlarge f.2.2).run
    (GC.explicit_correct (enlarge f.2.2) (by omega)) (attach x 0) h room
  rw [enlarge_correct] at p
  simp only [encode,selected]
  exact p.map_proj wire_cost
end CompactFE.AnyInput
