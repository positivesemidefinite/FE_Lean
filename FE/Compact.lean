module
public import FE.Encrypt
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Compact public keys, ciphertexts and encryption circuits from costs of
the two raw generator circuits and of the short leaf evaluator. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Shared Complexity Cryptography Stretch Filter
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 2700000
variable {κ c₀ a₀ u : ℕ} {sel : Bool}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)

def size (sel : Bool) (i : Index) := if sel then i.1 else i.1+i.2
def allowance (sel : Bool) (a : ℕ) (i : Index) := (size sel i + 2)^a

structure PublicCost (d : ℕ) : Prop where
  width : ∀ i, (D.family O).width i ≤ allowance sel d i
  short : ∀ i, HasCirc (fun w : State (shortDim u i) =>
    raw (D.short i).sampler w.1 w.2) (allowance sel d i)
  long : ∀ i, HasCirc (fun w : State (longDim u sel i) =>
    raw (D.long i).sampler w.1 w.2) (allowance sel d i)
  seed : ∀ i, HasCirc (D.Evaluation O i) (allowance sel d i)

def description (u : ℕ) (l : ℕ) :=
  let t := shortDim u (l,0)
  samples t * t * ell t + 2*shortSeed t

theorem desc_poly (u : ℕ) : PolyBounded (description u) := by
  let t := fun l => shortDim u (l,0)
  have ht : PolyBounded t := PolyBounded.id.of_eventually_le (short_small u)
  have hs := seed_poly ht (fun i => ⟨_,le_max_left _ _,rfl⟩)
  have hm := sample_poly ht
  exact (((hm.mul ht).mul (show PolyBounded (fun i => ell (t i)) by unfold ell; fun_prop))).add
    ((PolyBounded.const 2).mul hs)

def perBit (h k r : ℕ) := h + r + (1+k) + encCost 1 k r r r
theorem perBit_bound (h k r n : ℕ) :
    h+r ≤ max 1 n * perBit h k r ∧
    h+n*(1+k) ≤ max 1 n * perBit h k r ∧
    encCost n k r r r ≤ max 1 n * perBit h k r := by
  unfold perBit encCost
  rcases le_total n 1 with hn|hn
  · rw [max_eq_left hn,one_mul]
    interval_cases n <;> simp only [zero_mul,one_mul] <;> omega
  · rw [max_eq_right hn]
    have h₁ := Nat.le_mul_of_pos_left h hn
    have h₂ := Nat.le_mul_of_pos_left r hn
    constructor
    · exact le_trans (Nat.add_le_add h₁ h₂) (by rw [←mul_add]; apply Nat.mul_le_mul_left; omega)
    constructor
    · exact le_trans (Nat.add_le_add_right h₁ _) (by rw [←mul_add]; apply Nat.mul_le_mul_left; omega)
    · simp only [one_mul,mul_add,add_mul,mul_assoc]
      omega

theorem limit (d : ℕ) : ∃ c : ℕ, ∀ i : Index,
    max 1 i.2 * perBit (description u i.1) (k u sel i) (allowance sel d i) ≤ publicLimit sel c i := by
  obtain ⟨a,ha⟩ := polyBounded_iff_le_pow.mp (desc_poly u)
  let f (j : ℕ) := longSeed (longDim u true (j,0))
  have h : PolyBounded f := long_poly (u := u) (sel := true) (f := fun _ => 0) (by fun_prop)
  obtain ⟨c,hc⟩ := polyBounded_iff_le_pow.mp
    (show PolyBounded (fun j => perBit ((j+2)^a) (f j) ((j+2)^d)) by
      unfold perBit encCost; fun_prop)
  refine ⟨c+1,?_⟩
  intro i
  have he : k u sel i = f (size sel i) := by cases sel <;> rfl
  have low : i.1 ≤ size sel i := by unfold size; split <;> omega
  have h' : perBit (description u i.1) (k u sel i) (allowance sel d i) ≤ (size sel i+2)^c := by
    rw [he]
    apply le_trans _ (hc _)
    have le := (ha i.1).trans (Nat.pow_le_pow_left (Nat.add_le_add_right low 2) a)
    unfold perBit allowance
    gcongr
  apply (Nat.mul_le_mul_left _ h').trans
  cases sel
  · simp only [publicLimit,size,Bool.false_eq_true,if_false,pow_succ']
    gcongr; omega
  · simp only [publicLimit,size,if_true]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem compact {d : ℕ} (h : D.PublicCost O d) : ∃ c : ℕ, ∀ i : Index,
    (samples (shortDim u i)*shortDim u i*ell (shortDim u i) + (D.family O).width i ≤ publicLimit sel c i) ∧
    b u i + i.2*(1+k u sel i) ≤ publicLimit sel c i ∧
    HasCirc ((D.family O).encrypt i) (publicLimit sel c i) := by
  obtain ⟨c,hc⟩ := limit (u := u) (sel := sel) d
  refine ⟨c,?_⟩
  intro i
  obtain ⟨x,y,z⟩ := perBit_bound (description u i.1) (k u sel i) (allowance sel d i) i.2
  refine ⟨le_trans (Nat.add_le_add ?_ (h.width i)) (x.trans (hc i)),
    le_trans (Nat.add_le_add_right ?_ _) (y.trans (hc i)),
    (D.encrypt_cost O i (h.short i) (h.long i) (h.seed i)).mono (z.trans (hc i))⟩
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_left _ _
end CompactFE.Dynamic.Construction
