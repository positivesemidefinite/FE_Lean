module
public import FE.Residue
public import Shared.Complexity.Bits.Binary
@[expose] public section


/-! Explicit Boolean circuits for unsigned binary words. -/
noncomputable section
namespace CompactFE.Interval
open Complexity Cryptography
set_option maxHeartbeats 1500000
variable {b : ℕ}

theorem lt_cost (b : ℕ) :
    HasCirc (fun x : Str b × Str b => if num x.1 < num x.2 then (1:F2) else 0) (6*b) := by
  induction b with
  | zero =>
    refine (IsProj.const (0:F2)).hasCirc.congr fun x => ?_
    simp [num]
  | succ b ih =>
    let P := Str (b+1) × Str (b+1)
    have hi : IsProj (fun x : P => (Fin.init x.1, Fin.init x.2)) := by
      change IsProj (fun x : P => ((fun i : Fin b => x.1 i.castSucc),fun i : Fin b => x.2 i.castSucc))
      unfold P; fun_prop
    have X : HasCirc (fun x : P => x.1 (Fin.last b)) 0 := IsProj.hasCirc (by unfold P; fun_prop)
    have Y : HasCirc (fun x : P => x.2 (Fin.last b)) 0 := IsProj.hasCirc (by unfold P; fun_prop)
    have I : HasCirc (fun _ : P => (1:F2)) 0 := (IsProj.const _).hasCirc
    refine (((X.op (·+·) I).mul Y).op (·+·) ((ih.comp_proj hi).mul
      ((X.op (·+·) Y).op (·+·) I))).mono ?_ |>.congr fun x => ite_num_lt_succ _ _
    omega

def invWord (x : Str b) : Str b := fun i => x i + 1

theorem inv_num (x : Str b) : num x + num (invWord x) + 1 = 2^b := by
  induction b with
  | zero => simp [num]
  | succ b ih =>
    rw [num_succ, num_succ (invWord x),pow_succ]
    have hx : (x (Fin.last b)).val + (invWord x (Fin.last b)).val = 1 := by
      unfold invWord; generalize x (Fin.last b) = z; decide +revert
    have he : Fin.init (invWord x) = invWord (Fin.init x) := rfl
    rw [he]; nlinarith [ih (Fin.init x),congrArg (2^b * ·) hx]

theorem inv_cost (b : ℕ) : HasCirc (@invWord b) b := by
  have P (i : Fin b) : HasCirc (fun x : Str b => invWord x i) 1 :=
    IsProj.op (·+·) (IsProj.apply i) (IsProj.const 1)
  simpa using HasCirc.pi_const (f := @invWord b) P

theorem digit_nat (n j : ℕ) : binDigit n j = ((n / 2^j : ℕ) : F2) := by
  rw [binDigit, Nat.testBit_eq_decide_div_mod_eq]
  generalize n / 2^j = t
  apply ZMod.val_injective
  rcases Nat.mod_two_eq_zero_or_one t with h|h <;> simp [h, ZMod.val_natCast, ZMod.val_one]

theorem digit_add (n m j : ℕ) : binDigit (n+m) j =
    binDigit n j + binDigit m j +
      (if num (invWord (bin j n)) < num (bin j m) then 1 else 0) := by
  rw [digit_nat, digit_nat, digit_nat,Nat.add_div (by positivity),Nat.cast_add,Nat.cast_add]
  have h := inv_num (bin j n)
  rw [num_bin_eq_mod] at h
  rw [num_bin_eq_mod]
  split_ifs <;> first | omega | simp

theorem truncate_cost (j : ℕ) (h : j ≤ b) : IsProj (fun x : Str b => bin j (num x)) := by
  have e : (fun x : Str b => bin j (num x)) = fun x i => x (Fin.castLE h i) := by
    funext x i
    exact congrFun (bin_num x) (Fin.castLE h i)
  rw [e]; fun_prop

def addGates (b : ℕ) := b*(7*b+2)
theorem add_cost (b : ℕ) :
    HasCirc (fun x : Str b × Str b => bin b (num x.1 + num x.2)) (addGates b) := by
  unfold addGates; conv_rhs => rw [← Fintype.card_fin b]
  apply HasCirc.pi_const
  intro i
  have p := truncate_cost i.val i.isLt.le
  have carry := (lt_cost i.val).comp (((inv_cost i.val).comp_proj (p.comp IsProj.id.fst)).prodMk
    ((p.comp IsProj.id.snd).hasCirc (s := 0)))
  have digit : HasCirc (fun z : Str b × Str b => z.1 i + z.2 i) 1 := IsProj.op (·+·) (by fun_prop) (by fun_prop)
  refine ((digit.op (·+·) carry).mono ?_).congr fun z => ?_
  · rw [Fintype.card_fin]; omega
  · rw [bin,digit_add]
    change bin b (num z.1) i + bin b (num z.2) i + _ = _
    rw [bin_num,bin_num]

theorem add_bin (b n m : ℕ) :
    bin b (num (bin b n) + num (bin b m)) = bin b (n+m) := by
  rw [num_bin_eq_mod,num_bin_eq_mod,← bin_mod b (n+m), Nat.add_mod,bin_mod]

def subWord (x y : Str b) := bin b (num x + num (invWord y) + 1)

theorem sub_word {x y : Str b} (hy : num y ≤ num x) :
    num (subWord x y) = num x - num y := by
  have E := inv_num y
  have L := num_lt x
  rw [subWord,num_bin_eq_mod,show num x + num (invWord y) + 1 = num x - num y + 2^b by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

def subGates (b : ℕ) := 2*addGates b+b
theorem sub_cost (b : ℕ) :
    HasCirc (fun x : Str b × Str b => subWord x.1 x.2) (subGates b) := by
  have t := (add_cost b).comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk
    ((inv_cost b).comp_proj (IsProj.id (α := Str b × Str b)).snd))
  have p := (add_cost b).comp (t.prodMk ((IsProj.const (bin b 1)).hasCirc (s := 0)))
  exact (p.congr fun x => (add_bin b _ 1).symm).mono (by unfold subGates; omega)

def mulGates (b r : ℕ) := b*(3*r+addGates r)
theorem mul_cost (b r c : ℕ) :
    HasCirc (fun x : Str b => bin r (num x * c)) (mulGates b r) := by
  let g (i : Fin b) (x : Str b) := (x i).val * 2^i.val * c
  have hg (i : Fin b) : HasCirc (fun x : Str b => bin r (g i x)) (3*r) := by
    have hc : HasCirc (fun x : Str b => x i) 0 := (IsProj.apply i).hasCirc
    refine ((hc.ite (IsProj.hasCirc (s := 0) (IsProj.const (bin r (2^i.val*c))))
      (IsProj.hasCirc (s := 0) (IsProj.const (bin r 0)))).mono ?_).congr fun x => ?_
    · simp
    · rcases F2.eq_zero_or_one (x i) with h|h <;> simp [g,h,ZMod.val_one]
  have sum (T : Finset (Fin b)) : HasCirc (fun x : Str b => bin r (∑ i ∈ T, g i x))
      (T.card*(3*r+addGates r)) := by
    induction T using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact (IsProj.const _).hasCirc
    | @insert i T hi ih =>
      rw [Finset.card_insert_of_notMem hi,add_mul,one_mul]
      refine (((add_cost r).comp ((hg i).prodMk ih)).mono (by omega)).congr fun x => ?_
      rw [Finset.sum_insert hi,add_bin]
  simp only [num,Finset.sum_mul,mulGates]
  simpa only [Finset.card_univ,Fintype.card_fin] using sum Finset.univ

theorem block_cost (b r c : ℕ) :
    HasCirc (fun x : Str b => bin b (num x * c / 2^r)) (mulGates b (b+r)) := by
  let shift (v : Str (b+r)) := fun i : Fin b => v ⟨i.val+r,by omega⟩
  have w : IsProj shift := by unfold shift; fun_prop
  refine (w.comp_circ (mul_cost b (b+r) c)).congr fun x => ?_
  funext i
  simp only [shift,bin,binDigit,Nat.testBit_div_two_pow]

end CompactFE.Interval
