module
public import FE.Sample
@[expose] public section


/-! Arithmetic decoding from one fixed binary seed. The efficient core
uses integer multiplication, division, comparison and subtraction on a
single list of weighted residues. No table of error vectors is built. -/
namespace CompactFE.Interval
open Cryptography Complexity
open scoped Classical
set_option maxHeartbeats 2100000
variable {X : Type} [Inhabited X] {s : List X} {M L N c : ℕ}

def block (M : ℕ) (w : X → ℕ) (L : ℕ) (x : X) := L*w x / M

def scan (b : X → ℕ) : List X → ℕ → X × ℕ
  | [], _ => (default,0)
  | x :: xs, t => if t < b x then (x,t) else scan b xs (t - b x)

def decode (s : List X) (M : ℕ) (w : X → ℕ) : (m : ℕ) → ℕ → ℕ → Fin m → X
  | 0, _, _ => Fin.elim0
  | m+1, L, t =>
    let z := scan (block M w L) s t
    Fin.cons z.1 (decode s M w m (block M w L z.1) z.2)

noncomputable section
def hits {Z : Type} (L : ℕ) (g : ℕ → Z) (E : Z → Prop) : ℝ :=
  ∑ t ∈ Finset.range L, if E (g t) then (1:ℝ) else 0

theorem hits_nonneg {Z : Type} (g : ℕ → Z) (E : Z → Prop) : 0 ≤ hits L g E := by
  unfold hits
  exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

omit [Inhabited X] in
theorem capacity {b : X → ℕ} (h : (s.map b).sum ≤ L) (x : X) (hx : x ∈ s) : b x ≤ L :=
  (List.single_le_sum (l := s.map b) (fun _ _ => Nat.zero_le _) (b x) (List.mem_map_of_mem hx)).trans h

theorem count_scan {Z : Type} (b : X → ℕ) (s : List X) (g : X → ℕ → Z) (E : Z → Prop)
    (L : ℕ) (h : (s.map b).sum ≤ L) :
    (s.map (fun x => hits (b x) (g x) E)).sum ≤
      hits L (fun t => let z := scan b s t; g z.1 z.2) E := by
  induction s generalizing L with
  | nil => exact hits_nonneg _ _
  | cons x s ih =>
    simp only [List.map_cons,List.sum_cons] at h ⊢
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show b x ≤ L by omega)
    rw [hits,hits,Finset.sum_range_add]
    apply add_le_add
    · exact le_of_eq (Finset.sum_congr rfl fun t ht => by rw [scan,if_pos (Finset.mem_range.mp ht)])
    · apply (ih l (by omega)).trans
      unfold hits
      exact le_of_eq (Finset.sum_congr rfl fun t _ => by
        dsimp -failIfUnchanged only
        rw [scan,if_neg (by omega : ¬b x + t < b x),Nat.add_sub_cancel_left])

structure Table (μ : Law X) (s : List X) (N c M : ℕ) (w : X → ℕ) : Prop where
  positive : 0 < c
  size : s.length ≤ c
  unique : s.Nodup
  large : N*2*c ≤ M
  nonzero : 0 < M
  floor : ∀ x ∈ s, (w x:ℝ) ≤ μ.mass x*M ∧ μ.mass x*M ≤ w x + (2:ℝ)

variable {μ : Law X} {w : X → ℕ}
omit [Inhabited X] in
theorem blocks (h : Table μ s N c M w) (L : ℕ) (x : X) (hx : x ∈ s) :
    (block M w L x:ℝ) ≤ (L:ℝ)*μ.mass x := by
  have hm := h.nonzero
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (M:ℝ))).mp
  rw [mul_assoc]
  exact le_trans (by exact_mod_cast Nat.div_mul_le_self (L*w x) M :
    (block M w L x:ℝ)*M ≤ L*(w x:ℝ))
    (mul_le_mul_of_nonneg_left (h.floor x hx).1 (by positivity))

omit [Inhabited X] in
theorem room [Fintype X] (h : Table μ s N c M w) (L : ℕ) :
    (s.map (block M w L)).sum ≤ L := by
  rw [← List.sum_toFinset _ h.unique]
  have e : (∑ x ∈ s.toFinset, (block M w L x:ℝ)) ≤ L := by
    apply (Finset.sum_le_sum (s := s.toFinset) (fun x hx =>
      blocks h L x (List.mem_toFinset.mp hx))).trans
    rw [← Finset.mul_sum,← Law.pr_mem]
    exact mul_le_of_le_one_right (by positivity) (μ.pr_le_one _)
  exact_mod_cast e

omit [Inhabited X] in
theorem rounding (h : Table μ s N c M w) (hL : L ≤ N) (x : X) (hx : x ∈ s) :
    L*μ.mass x ≤ (block M w L x:ℝ) + (1+1/(c:ℝ)) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast h.nonzero
  have hc : 0 < (c:ℝ) := by exact_mod_cast h.positive
  have l : (L:ℝ)*2 ≤ M / (c:ℝ) :=
    (le_div_iff₀ hc).mpr (by exact_mod_cast (Nat.mul_le_mul_right c (Nat.mul_le_mul_right 2 hL)).trans h.large)
  have f : (L:ℝ)*w x < ((block M w L x:ℝ)+1)*M := by
    exact_mod_cast Nat.lt_mul_div_succ (L*w x) h.nonzero |>.trans_eq (Nat.mul_comm _ _)
  apply (mul_le_mul_iff_left₀ hm).mp
  rw [mul_assoc,add_mul,add_mul,one_mul,one_div_mul_eq_div]
  linarith [mul_le_mul_of_nonneg_left (h.floor x hx).2 (by positivity : 0 ≤ (L:ℝ))]
end
end CompactFE.Interval
