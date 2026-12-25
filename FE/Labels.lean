module
public import Mathlib.Algebra.BigOperators.Expect
public import Shared.Cryptography.Definitions.Attackers
public import Vendor.Garbled
@[expose] public section


/-! Section 4.2. The same outer table is used for every issued key.
The second component of a label is indexed by the colour, not by the message. -/
namespace CompactFE
open Complexity Cryptography
open PIR.OneRound
open scoped BigOperators
noncomputable section
variable {n k b l : ℕ}

abbrev Lbl (k : ℕ) := F2 × Str k
abbrev Rows (n k : ℕ) := Fin n → F2 → Lbl k
abbrev Active (n k : ℕ) := Fin n → Lbl k
abbrev Bundle (n k : ℕ) := Str n × (Fin n → F2 → Str k)
abbrev CT (b n k : ℕ) := Str b × Active n k
abbrev Mask (k l : ℕ) := Str k → Str l → Lbl k

theorem flip (x y : F2) : x + y + y = x := by revert x y; decide
theorem colour_ne (u : F2) : u + 1 ≠ u := by revert u; decide

def outer (r : Bundle n k) : Rows n k :=
  fun i v => (v + r.1 i, r.2 i (v + r.1 i))

def chooseRows (a : Rows n k) (x : Str n) : Active n k := fun i => a i (x i)

def wrap (P : Mask k l) (j : Str l) (r : Bundle n k) (a : Rows n k) : Rows n k :=
  fun i u => a i (u + r.1 i) + P (r.2 i u) j

def unwrap (P : Mask k l) (j : Str l) (d : Rows n k) (x : Active n k) : Active n k :=
  fun i => d i (x i).1 - P (x i).2 j

theorem recover (P : Mask k l) (j : Str l) (r : Bundle n k) (a : Rows n k) (x : Str n) :
    unwrap P j (wrap P j r a) (chooseRows (outer r) x) = chooseRows a x := by
  funext i
  simp only [unwrap, wrap, chooseRows, outer, flip, add_sub_cancel_right]

/-- A ciphertext consists of a tag and n pairs, each a colour and a k-bit seed. -/
theorem ciphertext_length (b n k : ℕ) :
    Fintype.card (CT b n k) = 2 ^ (b + n * (1+k)) := by
  simp only [CT, Active, Lbl, Str, F2, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]
  rw [pow_add, Nat.mul_comm n, pow_mul, pow_add, pow_one]

/-- A fixed message determines a bijection from (permutation bits, two keys)
to the transmitted labels and the untransmitted keys. -/
def split (x : Str n) : Bundle n k ≃ Active n k × (Fin n → Str k) where
  toFun r := (chooseRows (outer r) x, fun i => r.2 i (x i + r.1 i + 1))
  invFun v := (fun i => (v.1 i).1 + x i, fun i u =>
    if u = (v.1 i).1 then (v.1 i).2 else v.2 i)
  left_inv r := by
    apply Prod.ext
    · funext i
      exact show x i + r.1 i + x i = r.1 i from
        by rw [add_comm (x i), flip]
    · funext i u
      change (if u = x i + r.1 i then r.2 i (x i + r.1 i)
              else r.2 i (x i + r.1 i + 1)) = r.2 i u
      have h : ∀ a c : F2, c = a ∨ c = a + 1 := by decide
      rcases h (x i + r.1 i) u with rfl | rfl <;> simp
  right_inv v := by
    have e (i : Fin n) : x i + ((v.1 i).1 + x i) = (v.1 i).1 := by
      rw [← add_assoc, add_comm (x i), flip]
    apply Prod.ext <;> funext i <;> simp [chooseRows,outer,e]

theorem split_uniform (x : Str n) (f : Active n k → (Fin n → Str k) → ℝ) :
    (𝔼 r : Bundle n k, f (chooseRows (outer r) x) (fun i => r.2 i (x i + r.1 i + 1))) =
      𝔼 a : Active n k, 𝔼 s : Fin n → Str k, f a s := by
  rw [← Finset.expect_product Finset.univ Finset.univ (fun z => f z.1 z.2),
    Finset.univ_product_univ]
  exact Fintype.expect_equiv (split x) _ _ (fun _ => rfl)

def joinRows (v : Active n k) (live dead : Active n k) : Rows n k :=
  fun i u => if u = (v i).1 then live i else dead i

/-- Both rows of each literal, including the row the holder cannot open. -/
theorem split_rows (r : Bundle n k) (P : Mask k l) (j : Str l) (x : Str n) (a : Rows n k) :
    let v := split x r
    wrap P j r a = joinRows v.1 (fun i => a i (x i) + P (v.1 i).2 j)
      (fun i => a i (x i + 1) + P (v.2 i) j) := by
  intro v
  funext i u
  change a i (u + r.1 i) + P (r.2 i u) j =
    if u = x i + r.1 i then a i (x i) + P (r.2 i (x i + r.1 i)) j
    else a i (x i + 1) + P (r.2 i (x i + r.1 i + 1)) j
  have h : ∀ a c : F2, c = a ∨ c = a + 1 := by decide
  rcases h (x i + r.1 i) u with rfl | rfl
  · rw [if_pos rfl, flip]
  · rw [if_neg (colour_ne _), add_right_comm (x i + r.1 i) 1, flip]

/-- Instantiate the inner garbling with the local verified binary-gate network. -/
theorem net_decrypt {O : Type} (C : Net O (Fin n)) (p : Pad (Str k))
    (coins : ℕ → Pair (Str k)) (inputs : Fin n → Pair (Str k))
    (r : Bundle n k) (P : Mask k l) (j : Str l) (x : Str n) :
    (C.garble p coins 0 inputs).run p 0
      (unwrap P j (wrap P j r (fun i => (inputs i).select))
        (chooseRows (outer r) x)) = C.eval x := by
  rw [recover]
  exact garbling_correct p coins C 0 inputs x

end
end CompactFE
