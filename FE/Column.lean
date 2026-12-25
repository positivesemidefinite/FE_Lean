module
public import FE.Garbling
public import FE.Generator
public import Foundations.Prob.Hash
@[expose] public section


/-! The common column of Lemma 3.3. Universality over a ring follows
from a single differing bit, so the modulus need not be prime. -/
noncomputable section
namespace CompactFE.Binary
open Cryptography Complexity
open scoped Classical
set_option maxHeartbeats 2300000
variable {q d p : ℕ} [NeZero q]
abbrev Vec (q p : ℕ) := Fin p → ZMod q
abbrev Rows (q p d : ℕ) := Fin p → Vec q d

def pick (k : Str p) (x : Vec q p) : ZMod q := ∑ i, if k i = 1 then x i else 0
def column (k : Str p) : Rows q p d →+ Vec q d where
  toFun a j := pick k (fun i => a i j)
  map_zero' := by ext; simp [pick]
  map_add' a b := by
    funext j
    simp only [pick, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp

theorem onto (k l : Str p) (ne : k ≠ l) :
    Function.Surjective (column (q := q) (d := d) k - column (q := q) (d := d) l) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  intro y
  let z := if k i = 1 then y else -y
  refine ⟨fun j => if i = j then z else 0,?_⟩
  funext j
  have eq (b : Str p) :
      column b (fun a => if i = a then z else 0) j = if b i = 1 then z j else 0 := by
    change (∑ a, if b a = 1 then (if i = a then z else 0) j else 0) = _
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ h; simp [Ne.symm h]
    · simp
  rw [AddMonoidHom.sub_apply,Pi.sub_apply,eq,eq]
  rcases Pke.F2.eq_zero_or_one (k i) with h|h <;>
    rcases Pke.F2.eq_zero_or_one (l i) with h'|h' <;> simp_all [z]

def paired (a : Rows q p d × Str p) := (a.1,column a.2 a.1)

theorem extracted {δ : ℝ} (pos : 0 ≤ δ) (le : (q:ℝ)^d ≤ 4 * δ^2 * 2^p) :
    Close δ (law (paired (q := q) (p := p) (d := d))) (unif _) := by
  have card : (Fintype.card (Vec q d):ℝ) ≤ 4 * δ^2 * Fintype.card (Str p) := by
    simpa [Vec,Str,F2,ZMod.card] using le
  have h := Pke.leftover_hash_add column (onto (q := q) (d := d) (p := p)) pos card
  intro E
  have t := h E
  rw [← Pke.law_id (Ω := Rows q p d × Vec q d), GC.probabilities, GC.probabilities] at t
  exact t

theorem extracted_level (h : 3*(d*ell d) ≤ p) :
    Close (1/(2:ℝ)^(d*ell d))
      (law (paired (q := modulus d) (p := p) (d := d))) (unif _) := by
  apply extracted (by positivity)
  rw [modulus,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm (ell d) d]
  exact le_trans (by linarith [show 0 < (2:ℝ)^(d*ell d) by positivity])
    (Pke.two_mul_two_pow_le h)
end CompactFE.Binary
