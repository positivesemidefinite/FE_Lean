module
public import FE.BinCalc
@[expose] public section


/-! A circuit for the full interval scan, with the selected interval
length returned along with the decoded symbol and the residual seed. -/
noncomputable section
namespace CompactFE.Interval
open Complexity Cryptography
set_option maxHeartbeats 2400000
variable {X : Type} [Inhabited X] [Bits X] {b r : ℕ} {w : X → ℕ}

def scanStep (v b r : ℕ) :=
  6*b + 3*mulGates b (b+r) + subGates b + 3*(v+(b+b))

def select (r : ℕ) (w : X → ℕ) (s : List X) (p : Str b × Str b) :=
  let f := block (2^r) w (num p.1)
  let a := scan f s (num p.2)
  (a.1,bin b (f a.1),bin b a.2)

omit [Bits X] [Inhabited X] in
theorem block_bound (hw : ∀ x, w x ≤ 2^r) (x : X) (L : ℕ) :
    block (2^r) w L x ≤ L :=
  (Nat.div_le_div_right (Nat.mul_le_mul_left L (hw x))).trans
    (by rw [Nat.mul_div_cancel _ (by positivity)])

theorem scan_cost (hw : ∀ x, w x ≤ 2^r) (s : List X) (b : ℕ) :
    HasCirc (select (b := b) r w s) ((s.length+1)*scanStep (len X) b r) := by
  let P := Str b × Str b
  have B (x : X) : HasCirc (fun p : P => bin b (block (2^r) w (num p.1) x))
      (mulGates b (b+r)) := (block_cost b r (w x)).comp_proj IsProj.id.fst
  induction s with
  | nil =>
    have H := ((IsProj.const (default : X)).hasCirc (s := 0)).prodMk
      ((B default).prodMk ((IsProj.const (bin b 0)).hasCirc (s := 0)))
    refine H.mono ?_
    simp only [List.length_nil,zero_add,one_mul,scanStep]
    omega
  | cons x s ih =>
    have F : HasCirc (fun p : P => p.1) 0 := IsProj.id.fst.hasCirc
    have T : HasCirc (fun p : P => p.2) 0 := IsProj.id.snd.hasCirc
    have I := T.prodMk (B x)
    have C := (lt_cost b).comp I
    have Y := ((IsProj.const x).hasCirc (s := 0)).prodMk ((B x).prodMk T)
    have N := ih.comp (F.prodMk ((sub_cost b).comp I))
    refine ((C.ite Y N).mono ?_).congr fun p => ?_
    · rw [List.length_cons,Nat.succ_mul (s.length+1),len_prod,len_prod]
      simp only [len_fun,Fintype.card_fin,len_F2,mul_one,scanStep]
      omega
    · have h := (block_bound hw x (num p.1)).trans_lt (num_lt p.1)
      have e := num_bin h
      simp only [select,scan,e]
      by_cases a : num p.2 < block (2^r) w (num p.1) x
      · simp [a]
      · have d : num (bin b (block (2^r) w (num p.1) x)) ≤ num p.2 := e.le.trans (le_of_not_gt a)
        simp [a,sub_word d,e]

theorem cons_proj (m : ℕ) : IsProj (fun x : X × (Fin m → X) => (Fin.cons x.1 x.2 : Fin (m+1) → X)) := by
  apply IsProj.pi
  intro i
  cases i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; fun_prop
  | succ i => simp only [Fin.cons_succ]; fun_prop

theorem decode_cost (hw : ∀ x, w x ≤ 2^r) (s : List X) (m b : ℕ) :
    HasCirc (fun p : Str b × Str b => decode s (2^r) w m (num p.1) (num p.2))
      (m*((s.length+1)*scanStep (len X) b r)) := by
  induction m with
  | zero => exact (IsProj.const Fin.elim0).hasCirc
  | succ m ih =>
    let P := X × Str b × Str b
    have F : HasCirc (fun p : P => p.1) 0 := IsProj.id.fst.hasCirc
    have t := ((cons_proj (X := X) m).comp_circ (F.prodMk (ih.comp_proj IsProj.id.snd))).comp
      (scan_cost hw s b)
    refine (t.mono (by rw [Nat.succ_mul m,zero_add])).congr fun p => ?_
    let a := scan (block (2^r) w (num p.1)) s (num p.2)
    have h := (block_bound hw a.1 (num p.1)).trans_lt (num_lt p.1)
    have H (f : X → ℕ) (s : List X) (n : ℕ) : (scan f s n).2 ≤ n := by
      induction s generalizing n with
      | nil => exact Nat.zero_le _
      | cons x s ih =>
        rw [scan]; split
        · exact le_rfl
        · exact (ih _).trans (Nat.sub_le _ _)
    have k : a.2 < 2^b := (H _ _ _).trans_lt (num_lt p.2)
    simp only [decode,select]
    rw [num_bin h,num_bin k]

end CompactFE.Interval
