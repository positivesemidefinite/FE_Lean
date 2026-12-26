module
public import FE.Long
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Wiring fixed-width roots into the long generator costs zero gates.
The conversion between residue tables and strings is proved bit by bit. -/
noncomputable section
namespace CompactFE.Stretch
open Cryptography Complexity
open scoped Classical
variable {d m S r c B : ℕ} {ε : ℝ} {Y : Type}

theorem unpack {X : Type} [Bits X] [Fintype X] [Faithful X]
    (hc : Fintype.card X = 2^m) (hl : len X = m) :
    ∃ e : Str m ≃ X, IsProj e := by
  let i := Fintype.equivOfCardEq (α := Idx X) (β := Fin m)
    (by rw [card_idx,hl,Fintype.card_fin])
  let pack := fun x : X => fun j => bit (i.symm j) x
  have bi : Function.Bijective pack := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by rw [hc,Fintype.card_pi_const,ZMod.card]⟩
    intro x y he
    apply Faithful.inj
    funext p
    simpa only [pack,Equiv.symm_apply_apply,bits] using congrFun he (i p)
  let e := Equiv.ofBijective pack bi
  refine ⟨e.symm,?_⟩
  intro j
  refine Or.inl ⟨⟨i j,()⟩,?_⟩
  funext x
  have h : pack (e.symm x) (i j) = x (i j) := congrFun (e.apply_symm_apply x) (i j)
  simp only [pack,Equiv.symm_apply_apply] at h
  exact h.symm

theorem faithful (d : ℕ) : Faithful (ZMod (modulus d)) := by
  constructor
  intro x y h
  apply (binary_bijective d).1
  funext i
  exact congrFun h (show Idx (ZMod (modulus d)) from
    (⟨i.val,by rw [modulus,Nat.clog_pow _ _ (by decide)]; exact i.isLt⟩ :
    Fin (Nat.clog 2 (modulus d))))

theorem unpack_state (d : ℕ) : ∃ e : Str (longSeed d) ≃ State d, IsProj e := by
  letI : Faithful (ZMod (modulus d)) := faithful d
  apply unpack
  · rw [← Fintype.card_congr (initial d), Fintype.card_pi_const,ZMod.card]
  · have h : len (ZMod (modulus d)) = ell d := by
      change Nat.card (Fin (Nat.clog 2 (modulus d))) = _
      rw [Nat.card_fin,modulus,Nat.clog_pow _ _ (by decide)]
    simp only [State,PublicMatrix,len_prod,len_matrix,Fintype.card_fin,h,Str,len_fun,
      len_F2,mul_one,longSeed,mul_assoc]

theorem shaped [Bits Y] [AddCommGroup Y] [LinearBits Y] [Finite Y]
    {g : State d → Str (shortSeed d) × State d}
    (hg : Pseudorandom (law g) B ε) (hc : HasCirc g c)
    (room : S + r*c ≤ B) (size : len Y ≤ r*shortSeed d) :
    ∃ out : Str (longSeed d) → Y,
      Pseudorandom (law out) S (r*ε) ∧ HasCirc out (r*c) := by
  obtain ⟨e,he⟩ := unpack_state d
  obtain ⟨p,hp,u⟩ := projection (X := Fin r → Str (shortSeed d)) (Y := Y)
    (by simpa only [Str,len_fun,Fintype.card_fin,len_F2,mul_one] using size)
  obtain ⟨sec,cost⟩ := expand hg hc room p hp u
  refine ⟨fun z => p (stream g r (e z)),?_,cost.comp_proj he⟩
  rw [law_equiv e (fun w => p (stream g r w))]
  exact sec

end CompactFE.Stretch
