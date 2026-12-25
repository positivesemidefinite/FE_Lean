module
public import FE.Normalize
@[expose] public section


/-! A specific normalization of a query. First compute each input XOR,
then shift every gate of the supplied list by the input length. A
nonpreceding gate stays nonpreceding, as required by Gates.value. -/
noncomputable section
namespace CompactFE.GC
open Complexity Cryptography
set_option maxHeartbeats 1300000
variable {n o s : ℕ}

def inputPos (s : ℕ) (i : Fin n) : Fin (s+n) := ⟨i.val,by omega⟩
def gatePos (n : ℕ) (g : Fin s) : Fin (s+n) := ⟨n+g.val,by omega⟩

def splitPos (n s : ℕ) (j : Fin (s+n)) : Fin n ⊕ Fin s :=
  if h : j.val < n then .inl ⟨j.val,h⟩ else .inr ⟨j.val-n,by omega⟩

@[simp] theorem split_input (i : Fin n) : splitPos n s (inputPos s i) = .inl i := by
  simp [splitPos,inputPos]
@[simp] theorem split_gate (g : Fin s) : splitPos n s (gatePos n g) = .inr g := by
  simp [splitPos,gatePos]

theorem positions (j : Fin (s+n)) :
    (∃ i : Fin n, j = inputPos s i) ∨ ∃ g : Fin s, j = gatePos n g := by
  by_cases h : j.val < n
  · exact Or.inl ⟨⟨j.val,h⟩,rfl⟩
  · exact Or.inr ⟨⟨j.val-n,by omega⟩,Fin.ext (by simp [gatePos]; omega)⟩

abbrev WideWire (n s : ℕ) := (Fin n ⊕ Fin n) ⊕ F2 ⊕ Fin (s+n)
def shift (z : Fin n ⊕ F2 ⊕ Fin s) : WideWire n s :=
  z.elim (fun i => .inr (.inr (inputPos s i)))
    (Sum.elim (fun b => .inr (.inl b)) (fun g => .inr (.inr (gatePos n g))))

variable (C : Gates (Fin n) (Fin o) s)
def prefixed : Pke.Gates (Fin n ⊕ Fin n) (Fin o) (s+n) where
  op j := (splitPos n s j).elim (fun _ => (· + ·)) C.op
  left j := (splitPos n s j).elim (fun i => .inl (.inr i)) (fun g => shift (C.left g))
  right j := (splitPos n s j).elim (fun i => .inl (.inl i)) (fun g => shift (C.right g))
  out i := shift (C.out i)

variable (x y : Str n)
def assignment (j : Fin (s+n)) := (splitPos n s j).elim (y+x) (C.value (y+x))

theorem shift_read (g : Fin s) (z : Fin n ⊕ F2 ⊕ Fin s) :
    Pke.Gates.read (Sum.elim x y) (assignment C x y) (gatePos n g) (shift z) =
    z.elim (y+x) (Sum.elim id fun i => if i < g then C.value (y+x) i else 0) := by
  rcases z with i | b | j
  · have h : inputPos s i < gatePos n g := by
      change i.val < n + g.val
      omega
    simp [Pke.Gates.read,shift,h,assignment]
  · rfl
  · have eq : gatePos n j < gatePos n g ↔ j < g := Nat.add_lt_add_iff_left
    simp [Pke.Gates.read,shift,eq,assignment]

theorem prefixed_run : (prefixed C).run (Sum.elim x y) = C.run (y+x) := by
  have E : (prefixed C).value (Sum.elim x y) = assignment C x y := by
    apply Pke.Gates.value_unique
    intro j
    rcases positions j with ⟨i,rfl⟩|⟨g,rfl⟩
    · simp [prefixed,assignment,Pke.Gates.read]
    · simp only [prefixed,split_gate,Sum.elim_inr,shift_read]
      simp only [assignment,split_gate,Sum.elim_inr]
      rw [Gates.value]
  funext i
  rw [Pke.Gates.run_apply,E]
  simp only [prefixed,Gates.run]
  rcases C.out i with a | b | g <;> simp [shift,assignment]

def explicitNet (hn : 2 ≤ n) : Pke.Net (Fin n) (Fin n) (Nodes n o s) (Fin o) :=
  (prefixed C).net ⟨0,by omega⟩ ⟨1,by omega⟩

theorem explicit_correct (hn : 2 ≤ n) :
    (explicitNet C hn).Computes (fun x y => C.run (y+x)) := by
  have eq : (fun x y : Str n => C.run (y+x)) =
      (fun x y => (prefixed C).run (Sum.elim x y)) :=
    funext fun x => funext fun y => (prefixed_run C x y).symm
  rw [eq]
  exact (prefixed C).computes_net _ _ (by simp)

end CompactFE.GC
