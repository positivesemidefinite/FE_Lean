module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic
@[expose] public section


abbrev PIR.Bit := ZMod 2

namespace PIR.OneRound
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

/-- Each new gate may read any previous wire, including the same one twice. -/
inductive Net (O : Type) : Type → Type 1
  | output {I : Type} (out : O → I) : Net O I
  | gate {I : Type} (i j : I) (op : Bit → Bit → Bit) (next : Net O (Option I)) : Net O I

structure Pair (K : Type) where
  tag : Equiv.Perm Bit
  seed : Bit → K

abbrev Label (K : Type) := Bit × K
abbrev Pad (K : Type) := ℕ → Bool → K → Bit × Bit → Label K

variable {K I O : Type} [AddCommGroup K]

def Pair.select (p : Pair K) (a : Bit) : Label K := (p.tag a,p.seed a)

def push {A : Type} (x : A) (f : I → A) : Option I → A
  | none => x
  | some i => f i

def Net.eval : {I : Type} → Net O I → (I → Bit) → O → Bit
  | _, .output out, a => a ∘ out
  | _, .gate i j g c, a => c.eval (push (g (a i) (a j)) a)

/-- The evaluator receives the public wiring, encrypted tables and
output permutations. Gate functions do not appear in the packet. -/
inductive Packet (K O : Type) : Type → Type 1
  | output {I : Type} (out : O → I) (dec : O → Equiv.Perm Bit) : Packet K O I
  | gate {I : Type} (i j : I) (table : Bit × Bit → Label K)
      (next : Packet K O (Option I)) : Packet K O I

def crypt (p : Pad K) (r : ℕ) (u v : Label K) : Label K :=
  p r false u.2 (u.1,v.1) + p r true v.2 (u.1,v.1)

def Net.garble (p : Pad K) (coins : ℕ → Pair K) :
    {I : Type} → Net O I → ℕ → (I → Pair K) → Packet K O I
  | _, .output out, _, a => .output out (fun i => (a (out i)).tag.symm)
  | _, .gate i j g c, r, a =>
    .gate i j (fun z =>
      let x := (a i).tag.symm z.1
      let y := (a j).tag.symm z.2
      (coins r).select (g x y) + crypt p r ((a i).select x) ((a j).select y))
      (c.garble p coins (r+1) (push (coins r) a))

def Packet.run (p : Pad K) : {I : Type} → Packet K O I → ℕ → (I → Label K) → O → Bit
  | _, .output out dec, _, a => fun i => dec i (a (out i)).1
  | _, .gate i j table c, r, a =>
    c.run p (r+1) (push (table ((a i).1,(a j).1) - crypt p r (a i) (a j)) a)

def selected (a : I → Pair K) (x : I → Bit) := fun i => (a i).select (x i)

theorem garbling_correct (p : Pad K) (coins : ℕ → Pair K)
    (c : Net O I) (r : ℕ) (a : I → Pair K) (x : I → Bit) :
    (c.garble p coins r a).run p r (selected a x) = c.eval x := by
  induction c generalizing r with
  | output out =>
    funext i
    simp [Net.garble,Packet.run,selected,Pair.select,Net.eval]
  | gate i j g c ih =>
    rw [Net.garble,Packet.run,Net.eval]
    have eq (z : Pair K) (b : Bit) : z.tag.symm (z.select b).1 = b := z.tag.symm_apply_apply _
    simp only [selected,eq,add_sub_cancel_right]
    have e : push ((coins r).select (g (x i) (x j))) (selected a x) =
        selected (push (coins r) a) (push (g (x i) (x j)) x) := by
      funext t; cases t <;> rfl
    rw [e]
    exact ih _ _ _

/-- Both wrapped labels are sent. The stored seed determines which pad
can be computed. The other label is never needed for honest evaluation. -/
theorem wrapped_correct {J A : Type} (p : Pad K) (coins : ℕ → Pair K)
    (c : Net O (I ⊕ J)) (a : I ⊕ J → Pair K) (x : I → Bit)
    (cell : A → Bit) (read : J → A) (pad : A → Bit → J → Label K) :
    let sent := fun j v => (a (.inr j)).select v + pad (read j) v j
    let active := fun i => pad i (cell i)
    let labels := Sum.elim (fun i => (a (.inl i)).select (x i))
      (fun j => sent j (cell (read j)) - active (read j) j)
    (c.garble p coins 0 a).run p 0 labels = c.eval (Sum.elim x (cell ∘ read)) := by
  intro sent active labels
  rw [← garbling_correct p coins c 0 a]
  have eq : labels = selected a (Sum.elim x (cell ∘ read)) := by
    funext z; cases z <;> simp [labels,sent,active,selected]
  rw [eq]
end
end PIR.OneRound
