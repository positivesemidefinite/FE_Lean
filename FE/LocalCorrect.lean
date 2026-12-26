module
public import FE.LocalCoins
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
variable (D : Draw d) (j : Fin (longSeed d)) (x : Str p)
    (r : Roots n (longSeed d) Γ)

theorem at_row {o : ℕ} (N : Pke.Net (Fin n) (Fin n) Γ (Fin o)) (ρ : Pke.Garble.Row Γ) :
    encrypted D j x (extract r N ρ) =
      (GC.encode (D.indexed _ j) N (tape D j x r)).1.1 ρ := by
  have E (a b : F2) :
      fetch D j x ((N.table ρ.1 a b).elim Sum.inl fun i => (select r i).1) =
        (N.table ρ.1 a b).elim id (tape D j x r).1.1 := by
    cases N.table ρ.1 a b with
    | inl c => rfl
    | inr i =>
      have t := congrArg Prod.fst (at_input D j x r i)
      exact t
  simp only [encrypted,extract,at_previous,at_gate,E,at_block,GC.encode,garble,row]
  cases N.left ρ.1 <;> cases N.right ρ.1 <;> rfl

theorem at_live (i : Fin n) (w : Wire p) :
    active D j x (w,select r i) = outer (tape D j x r).1 i (read w x) := by
  simp only [active,at_input,read,outer]

theorem correct {I : Type} (f : Query n) (input : I → Str p → Str n)
    (i : I) (h : IsProj (input i)) (roots : Root (Idx (TapeFor f (longSeed d))) (longSeed d))
    (v : Idx (Message f (longSeed d))) :
    eval D j x (piece f (port h) roots v) =
    (circuit (D.produce _) (binEquiv p).symm j f (D.indexed _ j) input).item v
      (i,i,0,.inl roots) x := by
  simp only [Layout.item,Layout.filling,ite_self,Layout.values,circuit]
  rcases v with ((⟨ρ,b⟩|⟨q,b⟩)|⟨t,b⟩)|⟨t,b⟩
  · exact congrArg (fun z => bits z b) (at_row D j x roots (network f) ρ)
  · have eq := congrArg Prod.fst (at_gate D j x roots ((network f).out q))
    exact eq
  · have eq := at_live D j x roots (Fin.natAdd n t) (.inl 0)
    exact congrArg (fun z => bits z b) eq
  · have eq := at_live D j x roots (Fin.castAdd 2 t) (port h t)
    rw [port_correct] at eq
    exact congrArg (fun z => bits z b) eq

end CompactFE.Topology.Local
