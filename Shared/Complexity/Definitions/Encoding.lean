module
public import FE.Statement
public import FE.Base
@[expose] public section


/-!
# Data as bit strings

Data are written as nested pairs, that is, as binary trees, and a tree is written out in preorder.

**Numbers are written in unary** (`ℕ`, `ℤ`, `Fin n`, `ZMod n`), as suits a dimension, an index or a security
parameter. A number that is to be written in binary has the type `Binary ℕ`, `Binary ℤ`, and so on. A finite set is
written as the list of its members, and a function on a finite type as its table.
-/

noncomputable section

namespace Complexity


namespace Tree



/-- The tree that codes a truth value. -/
def ofBool (b : Bool) : Tree := if b then node nil nil else nil

/-- No word of a tree is a proper prefix of another. -/
theorem ofBool_injective : Function.Injective ofBool := by
  rintro (_ | _) (_ | _) h <;> simp_all [ofBool]


end Tree


export Coded (enc enc_injective)

variable {β γ : Type} [Coded β] [Coded γ]




/-! ## Bits, lists, pairs and alternatives -/

instance : Coded Tree := ⟨id, Function.injective_id⟩
instance : Coded Unit := ⟨fun _ => .nil, fun _ _ _ => rfl⟩
instance : Coded Empty := ⟨fun x => x.elim, fun x => x.elim⟩
instance : Coded Bool := ⟨Tree.ofBool, Tree.ofBool_injective⟩
/-- An element of a subtype is written as it stands. As the type of an input, a subtype is a promise. -/
instance {p : β → Prop} : Coded (Subtype p) := .comap Subtype.val Subtype.val_injective
instance : Coded (Option β) :=
  ⟨fun p => p.elim .nil fun b => .node (enc b) .nil, by
    rintro (_ | _) (_ | _) h <;> simp_all [enc_injective.eq_iff]⟩

/-! ## Numbers in unary -/

instance : Coded ℤ := .comap (fun z : ℤ => (z.toNat, (-z).toNat)) fun _ _ h => by
  simp only [Prod.mk.injEq] at h
  omega

/-! ## Numbers in binary -/

/-- A number that is to be written in binary. -/
@[ext] structure Binary (α : Type) : Type where
  val : α
deriving DecidableEq

/-- A natural number is the list of its binary digits, lowest first. -/
instance : Coded (Binary ℕ) := .comap (fun n : Binary ℕ => (List.range (n.val.log2 + 1)).map n.val.testBit) <| by
  have digit (n i : ℕ) : (((List.range (n.log2 + 1)).map n.testBit)[i]?).getD false = n.testBit i := by
    by_cases h : i < n.log2 + 1
    · simp [h]
    · rw [List.getElem?_eq_none (by simpa using h), Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_lt h)))]
      rfl
  exact fun m n h => Binary.ext <| Nat.eq_of_testBit_eq fun i =>
    (digit _ i).symm.trans ((congrArg (fun l => l[i]?.getD false) h).trans (digit _ i))
instance {n : ℕ} : Coded (Binary (Fin n)) :=
  .comap (fun x : Binary (Fin n) => Binary.mk x.val.val) fun _ _ h => Binary.ext (Fin.ext (Binary.mk.inj h))
instance {n : ℕ} [NeZero n] : Coded (Binary (ZMod n)) :=
  .comap (fun x : Binary (ZMod n) => Binary.mk x.val.val) fun _ _ h =>
    Binary.ext (ZMod.val_injective n (Binary.mk.inj h))
/-- An integer is its sign and its absolute value. -/
instance : Coded (Binary ℤ) := .comap (fun z : Binary ℤ => (decide (z.val < 0), Binary.mk z.val.natAbs)) fun _ _ h => by
  simp only [Prod.mk.injEq, decide_eq_decide, Binary.mk.injEq] at h
  exact Binary.ext (by omega)
/-- A rational number is its numerator and its denominator, in lowest terms. -/
instance : Coded (Binary ℚ) := .comap (fun q : Binary ℚ => (Binary.mk q.val.num, Binary.mk q.val.den)) fun _ _ h => by
  simp only [Prod.mk.injEq, Binary.mk.injEq] at h
  exact Binary.ext (Rat.ext h.1 h.2)

/-! ## Finite sets and tables -/





instance : Coded (Finset β) := .comap sorted fun s t h => Finset.ext fun b => by
  rw [← mem_sorted, h, mem_sorted]
instance [Finite β] : Coded (β ≃ γ) := .comap (fun σ : β ≃ γ => (σ : β → γ)) DFunLike.coe_injective

end Complexity
