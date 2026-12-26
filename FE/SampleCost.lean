module
public import FE.ScanCost
public import FE.Support
public import FE.RingCost
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Polynomial-size circuits for the Gaussian approximation, using the
same input length, table and decoder as the statistical estimate. -/
noncomputable section
namespace CompactFE.Interval
open Complexity Cryptography
set_option maxHeartbeats 2700000
variable {d p r : ℕ}

theorem order_bits (p : ℕ) :
    ∃ f : Str p → Str p, IsProj f ∧ ∀ x, num (f x) = (number p x).val := by
  induction p with
  | zero =>
    refine ⟨id,IsProj.id,fun x => ?_⟩
    simp [num]
  | succ p ih =>
    obtain ⟨f,w,e⟩ := ih
    let g (x : Str (p+1)) : Str (p+1) := Fin.snoc (f (Fin.tail x)) (x 0)
    refine ⟨g,?_,fun x => ?_⟩
    · apply IsProj.pi
      intro i
      cases i using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; fun_prop
      | cast j =>
        simp only [Fin.snoc_castSucc]
        apply (IsProj.apply j).comp
        apply w.comp
        change IsProj (fun x : Str (p+1) => fun i : Fin p => x i.succ)
        fun_prop
    · rw [num_succ]
      have h : Fin.init (g x) = f (Fin.tail x) := by
        funext i; simp [Fin.init,g]
      rw [h,e,show g x (Fin.last p) = x 0 by simp [g],add_comm]
      rfl

theorem sample_cost {X : Type} [Inhabited X] [Bits X] {w : X → ℕ}
    (hw : ∀ x, w x ≤ 2^r) (s : List X) (m p : ℕ) :
    HasCirc (sample s (2^r) w m p) (m*((s.length+1)*scanStep (len X) (p+1) r)) := by
  obtain ⟨f,wf,ef⟩ := order_bits p
  let g (x : Str p) : Str (p+1) := Fin.snoc (f x) 0
  have wg : IsProj g := by
    apply IsProj.pi
    intro i
    cases i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact IsProj.const _
    | cast j => simp only [Fin.snoc_castSucc]; exact (IsProj.apply j).comp wf
  refine ((decode_cost hw s m (p+1)).comp_proj ((IsProj.const (bin (p+1) (2^p))).prodMk wg)).congr fun x => ?_
  have h : Fin.init (g x) = f x := by funext i; simp [Fin.init,g]
  rw [num_bin (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self p)),num_succ (g x),h,ef]
  simp [sample,g]

def precision (d : ℕ) := coins d + 1 + (1+2*Nat.log 2 d)
def sampleGates (d : ℕ) :=
  samples d*((2*d^2+1)*scanStep (ell d) (coins d+1) (precision d))

theorem den_power (h : ∃ i : ℕ, d = 4^i) : den d = 2^precision d := by
  obtain ⟨i,rfl⟩ := h
  unfold den precision
  rw [pow_add,pow_add, pow_add, pow_one,mul_comm 2 (Nat.log _ _),pow_mul]
  have e : 2^Nat.log 2 (4^i) = 4^i := by
    change 2^Nat.log 2 ((2^2)^i) = (2^2)^i
    rw [← pow_mul,Nat.log_pow (by decide)]
  rw [e]

theorem sampler_cost (hd : 0 < d) (hp : ∃ i : ℕ, d = 4^i) :
    HasCirc (sampler hd) (sampleGates d) := by
  have hr := den_power hp
  have hw (x : ZMod (modulus d)) : ticks hd x ≤ 2^precision d := by
    rw [← hr]
    exact Approx.table_le hd _ _
  have he : len (ZMod (modulus d)) = ell d := by
    change Nat.card (Fin (Nat.clog 2 (modulus d))) = _
    rw [Nat.card_fin,modulus,Nat.clog_pow _ _ (by decide)]
  unfold sampler
  rw [hr]
  refine (sample_cost hw _ _ _).mono ?_
  rw [length_sorted,he,sampleGates]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right (clip_strict _) _))

end CompactFE.Interval
