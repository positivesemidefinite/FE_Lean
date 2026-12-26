module
public import FE.BinarySecret
public import FE.Modular
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Section 3.3. Decoding the affine row at the true key, with a
deterministic bound for every seed of the finite sampler. -/
noncomputable section
namespace CompactFE.Binary
open Cryptography Complexity Modular
open scoped Classical
set_option maxHeartbeats 2600000
variable {q d p r : ℕ} [NeZero q]

def center (q : ℕ) (u : F2) : ZMod q := if u = 1 then ↑(q/2 : ℕ) else 0

theorem read_center (hq : 4 ∣ q) {z : ℤ} (hz : 8 * |z| < (q:ℤ)) (u : F2) :
    D ((z : ZMod q) + center q u) = u := by
  have ha := abs_le.mp (le_refl |z|)
  let w := if u = 1 then q/2 else 0
  have e : (z : ZMod q) + center q u + (↑(q/4 : ℕ) : ZMod q) =
      ((z + (w:ℤ) + (↑(q/4 : ℕ):ℤ) : ℤ) : ZMod q) := by
    rw [Int.cast_add,Int.cast_add,Int.cast_natCast,Int.cast_natCast]
    by_cases h : u = 1 <;> simp only [h,center,w,if_true,if_false,eq_self,ite_false,Nat.cast_zero]
  have hw : w = q/2 ∨ w = 0 := by unfold w; split <;> simp
  have val : (↑((z : ZMod q) + center q u + (↑(q/4 : ℕ) : ZMod q)).val : ℤ) =
      z + (w:ℤ) + (↑(q/4 : ℕ):ℤ) := by
    rw [e,ZMod.val_intCast,Int.emod_eq_of_lt] <;> omega
  unfold D
  rcases Pke.F2.eq_zero_or_one u with h|h
  · rw [if_pos]; exact h.symm
    have a : w = 0 := by simp [w,h]
    omega
  · rw [if_neg]; exact h.symm
    have a : w = q/2 := by simp [w,h]
    omega

def entry (j : Fin p) (x : Row q p) (i : Fin p) (e : F2) : ZMod q :=
  (if i = j then x.2 else 0) - (if e = 1 then x.1 i else 0)

def write (j : Fin p) (x : Row q p) (i : Fin p) (e : F2) := unitVec (entry j x i e)
def offset (p q : ℕ) (u : F2) : Row q p := (0,center q u)

theorem row_sum (j : Fin p) (k : Str p) (x : Row q p) (u : F2) :
    (∑ i, residue (write j (x+offset p q u) i (k i))) =
      x.2 + center q u - pick k x.1 := by
  simp [write,residue_unitVec,entry,offset,Finset.sum_sub_distrib,pick]

theorem total (k : Str p) (v : Vec q (p+1)) (c : Vec q p) :
    (generate k v c).2 - pick k c = ∑ i, v i := by
  rw [Fin.sum_univ_succ]
  simp only [generate,cut,enc]
  abel

theorem true_bit (j : Fin p) (k : Str p) (x : Row q p) (u : F2) (hq : 4 ∣ q)
    {z : ℤ} (hz : 8*|z| < (q:ℤ)) (e : (z : ZMod q) = x.2 - pick k x.1) :
    D (∑ i, residue (write j (x+offset p q u) i (k i))) = u := by
  rw [row_sum,add_sub_right_comm,← e]
  exact read_center hq hz u

theorem true_key (j : Fin p) (i : ℕ) (hi : 1 ≤ i)
    {f : Str (coins (4^i)) → Vec (modulus (4^i)) (p+1)} (hf : bounded (4^i) f)
    (k : Str p) (x : Str (coins (4^i))) (c : Vec (modulus (4^i)) p) (u : F2) :
    D (∑ a, residue (write j (generate k (f x) c + offset p _ u) a (k a))) = u := by
  obtain ⟨z,hz,he⟩ := hf x
  have hq : 4 ∣ modulus (4^i) := by
    rw [Interval.power_mod]
    exact dvd_trans (dvd_pow_self _ (by omega : i ≠ 0)) (dvd_pow_self _ (by decide : 8 ≠ 0))
  have hs : 8*|z| < (modulus (4^i):ℤ) := by
    have hh := Interval.magnitude i hi
    have ht : 8*((samples (4^i):ℤ)*((4^i:ℕ):ℤ)^2) < (modulus (4^i):ℤ) := by exact_mod_cast hh
    omega
  exact true_bit j k _ u hq hs (he.trans (total k (f x) c).symm)
end CompactFE.Binary
