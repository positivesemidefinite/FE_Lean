module
public import FE.Literals
public import ThreeXors.Background.Garbling.PointAndPermute
@[expose] public section


/-! Interface to the verified point-and-permute garbling in Note 18.
The input to the public part of the network consists of the permuted
input colours. Its hidden input consists of the permutation bits. -/
noncomputable section
namespace CompactFE.GC
open Cryptography Complexity
open scoped Classical
set_option synthInstance.maxSize 4096
variable {X Y Z : Type} {S : ℕ} {ε : ℝ}

theorem circuits [Pke.Bits X] [Bits X] (same : Pke.inputs X = inputs X) (f : X → F2) :
    Pke.HasCirc f S ↔ HasCirc f S := by
  unfold Pke.HasCirc HasCirc
  rw [same]
  constructor
  · rintro ⟨n,hn,W,hW,h⟩
    refine ⟨n,hn,W,?_,h⟩
    clear h hn
    induction hW with
    | start => exact .start
    | gate op _ x y ih => exact .gate op ih x y
  · rintro ⟨n,hn,W,hW,h⟩
    refine ⟨n,hn,W,?_,h⟩
    clear h hn
    induction hW with
    | start => exact .start
    | gate op _ x y ih => exact .gate op ih x y

theorem probabilities [Finite Y] [Nonempty Y] (f : Y → X) (E : X → Prop) :
    (Pke.law f).pr E = (law f).pr E := by
  letI := Fintype.ofFinite Y
  change (Pke.unif Y).pr (fun x => E (f x)) = (unif Y).pr (fun x => E (f x))
  rw [Pke.pr_unif,pr_unif]

theorem indist [Pke.Bits X] [Bits X] [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
    (same : Pke.inputs X = inputs X) (f : Y → X) (g : Z → X) :
    Pke.Indist S ε (Pke.law f) (Pke.law g) ↔ Indist S ε (law f) (law g) := by
  unfold Pke.Indist Indist
  simp only [probabilities,circuits same]

open Pke.Garble
variable {n k : ℕ} {Γ O : Type} [Fintype Γ] [DecidableEq Γ] [Finite O]
variable (pad : Str k → Pke.Garble.Pads k Γ) (N : Pke.Net (Fin n) (Fin n) Γ O)
  (f : Str n → O → F2)
abbrev Randomness (n k : ℕ) (Γ : Type) := Bundle n k × Coins k Γ
abbrev RandomSimulation (n k : ℕ) (Γ : Type) :=
  Active n k × (Γ → Label k) × (Row Γ → Label k)
def encode (coins : Randomness n k Γ) : Literal n k (Garbled k Γ O) :=
  (garble pad N coins.2 coins.1.1 (fun i a => pad (coins.1.2 i a)),outer coins.1)
def decode (g : Garbled k Γ O) (v : Active n k) :=
  evaluate pad N (fun i => (v i).1) (fun i => pad (v i).2) g
def fake (z : O → F2) (coins : RandomSimulation n k Γ) :=
  (simulate pad N (fun i => (coins.1 i).1) (fun i => pad (coins.1 i).2)
    coins.2.1 coins.2.2 z, coins.1)

omit [DecidableEq Γ] [Finite O] in
theorem correct (h : N.Computes (fun x y => f (y+x))) (ω : Randomness n k Γ) (x : Str n) :
    decode pad N (encode pad N ω).1 (chooseRows (encode pad N ω).2 x) = f x := by
  have he := evaluate_garble pad (N := N) (fun i => x i + ω.1.1 i) h ω.2 ω.1.1
    (fun i a => pad (ω.1.2 i a))
  have ee : (fun i => x i + ω.1.1 i) + ω.1.1 = x := funext fun _ => flip _ _
  rw [ee] at he
  exact he

theorem inner (h : N.Computes (fun x y => f (y+x)))
    (secure : Pseudorandom (law pad) S ε) (x y : Str n)
    (act : Fin n → Pke.Garble.Pads k Γ) :
    Indist S (Fintype.card Γ * ε)
      (law fun q : Coins k Γ × (Fin n → F2 → Pke.Garble.Pads k Γ) =>
        garble pad N q.1 x fun i v => if v = y i then act i else q.2 i v)
      (law fun q : (Γ → Label k) × (Row Γ → Label k) =>
        simulate pad N y act q.1 q.2 (f (y+x))) := by
  have hpad : Pke.Pseudorandom S ε pad := by
    exact (indist (S := S) (ε := ε) (X := Pke.Garble.Pads k Γ) rfl pad id).mpr secure
  exact (indist (X := Garbled k Γ O) rfl _ _).mp (garble_indist (N := N) y act h hpad x)
end CompactFE.GC
