module
public import FE.PadRows
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Generating the modular pads in Section 3.3, including the cost of
printing the entire one-hot public table. -/
noncomputable section
namespace CompactFE.Binary
open Cryptography Complexity Modular
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {q d p r S H : ℕ} [NeZero q] {ε : ℝ} {J : Type} [Fintype J]

abbrev Side (q p r : ℕ) (J : Type) := Str p × (J → Str r × Vec q p)
abbrev Coins (q p r : ℕ) (J : Type) := Side q p r J × (J → F2)
def issued (f : Str r → Vec q (p+1)) (ω : Side q p r J) (j : J) :=
  generate ω.1 (f (ω.2 j).1) (ω.2 j).2

theorem batch_law (f : Str r → Vec q (p+1)) :
    law (issued (J := J) f) = batch J (law f) := by
  rw [law_prod,batch]
  apply Law.bind_congr
  intro k
  unfold issued
  rw [law_pi_eq_pi (fun _ : J => fun v : Str r × Vec q p => generate k (f v.1) v.2)]
  apply congrArg Law.pi
  funext j
  rw [law_prod]
  rfl

def price (q p n : ℕ) := n*(p*(2*(q*q*(2*Nat.clog 2 q + 2*q))))
def printAll (a : Fin p) (x : J → Row q p) := fun j => write a (x j)
def addBits (p q : ℕ) (u : J → F2) := fun j => offset p q (u j)

def shown (a : Fin p) (f : Str r → Vec q (p+1)) (ω : Coins q p r J) :=
  printAll a (issued f ω.1 + addBits p q ω.2)

theorem table_cost (a : Fin p) (u : J → F2) :
    HasCirc (fun x : J → Row q p => printAll a (x + addBits p q u)) (price q p (Fintype.card J)) := by
  apply HasCirc.pi_const
  intro j
  conv_rhs => rw [← Fintype.card_fin p]
  apply HasCirc.pi_const
  intro i
  have two : Fintype.card F2 = 2 := ZMod.card _
  conv_rhs => rw [← two]
  apply HasCirc.pi_const
  intro b
  let op := fun z : ZMod q × ZMod q =>
    unitVec ((if i = a then z.1 + center q (u j) else 0) - (if b = 1 then z.2 + 0 else 0))
  have small := (HasCirc.table op).comp_proj (f := fun x : J → Row q p => ((x j).2,(x j).1 i))
    (by fun_prop)
  have he : len (ZMod q) = Nat.clog 2 q := by
    change Nat.card (Fin (Nat.clog 2 q)) = _
    rw [Nat.card_fin]
  apply small.mono
  simp only [Fintype.card_prod,ZMod.card,len_prod,he,len_fun,Fintype.card_fin,len_F2,mul_one]
  exact le_of_eq (by ring)

theorem pads (a : Fin p) (f : Str r → Vec q (p+1))
    (h : Indist H ε (batch J (law f)) (unif _)) (room : S + price q p (Fintype.card J) ≤ H) :
    Indist S (ε+ε) (law fun ω : Coins q p r J => (shown a f ω,ω.2))
      (law fun z : Coins q p r J × (J → F2) => (shown a f z.1,z.2)) := by
  let V := fun x : J → Row q p => printAll a x
  let R := fun z : (J → Row q p) × (J → F2) => (V (z.1+addBits p q z.2),z.2)
  have h₁ : Indist S ε (law fun ω : Coins q p r J => (shown a f ω,ω.2)) (law R) := by
    apply Indist.law_prod'
    intro u
    rw [← batch_law] at h
    exact h.map ((table_cost (q := q) a u).prodMk ((IsProj.const u).hasCirc (s := 0))) room
  have ideal : law R = (law V).prod (unif (J → F2)) := by
    rw [← law_id (Ω := J → F2),← law_pair]
    rw [law_prod' R,law_prod' (fun z : (J → Row q p) × (J → F2) => (V z.1,z.2))]
    apply Law.bind_congr
    intro u; exact law_comp (law_add_right (addBits p q u)) (fun v => (V v,u))
  rw [ideal] at h₁
  have h₂ := h₁.prod_map_fst
  rw [law_prod (fun z : Coins q p r J × (J → F2) => (shown a f z.1,z.2))]
  exact h₂
end CompactFE.Binary
