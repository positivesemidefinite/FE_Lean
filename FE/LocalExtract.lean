module
public import FE.LocalWire
@[expose] public section
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CompactFE.Topology.Local
open Complexity Cryptography Machine Dynamic AnyInput Stretch
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2600000
variable {p n k d l : ℕ} {Γ : Type} [Fintype Γ] [Coded Γ]

open Pke.Garble
abbrev Roots (n k : ℕ) (Γ : Type) [Fintype Γ] := Root (Idx (GC.Randomness n k Γ)) k
abbrev length (k : ℕ) (Γ : Type) [Fintype Γ] := Draw.depth (Pke.Garble.Pads k Γ)

variable (r : Roots n k Γ)
def select (i : Fin n) : Node k :=
  (.inr (r (.inl (.inl ⟨i,()⟩))),fun b j => r (.inl (.inr ⟨i,b,j,()⟩)))
def gate (g : Γ) : Node k :=
  (.inr (r (.inr ⟨g,.inl ()⟩)),fun b j => r (.inr ⟨g,.inr ⟨b,j,()⟩⟩))
def previous (v : Fin n ⊕ Γ) : Node k :=
  v.elim (fun i => (.inl 0,(select r i).2)) (gate r)

def addresses (ρ : Pke.Garble.Row Γ) (s : F2) : Address k (length k Γ) :=
  fun i => bin (length k Γ) (rank (I := Idx (Pke.Garble.Pads k Γ)) ⟨(ρ,s),i⟩).val

variable {o : ℕ} (N : Pke.Net (Fin n) (Fin n) Γ (Fin o))
def extract (ρ : Pke.Garble.Row Γ) : Row k (length k Γ) :=
  (ρ.2,previous r (N.left ρ.1),previous r (N.right ρ.1),gate r ρ.1,
    (fun a b => (N.table ρ.1 a b).elim Sum.inl fun i => (select r i).1),addresses ρ)

def piece (f : Query n) (w : Fin n → Wire p)
    (roots : Root (Idx (TapeFor f k)) k) (v : Idx (Message f k)) :
    Piece p k (length k (GC.Nodes (n+2) f.1 f.2.1)) :=
  v.elim (Sum.elim (Sum.elim (fun i => .inl (extract roots (network f) i.1,i.2))
    (fun i => .inr (.inl (gate roots ((network f).out i.1)).1)))
    (fun i => .inr (.inr ((.inl 0,select roots (Fin.natAdd n i.1)),i.2))))
    (fun i => .inr (.inr ((w i.1,select roots (Fin.castAdd 2 i.1)),i.2)))

end CompactFE.Topology.Local
