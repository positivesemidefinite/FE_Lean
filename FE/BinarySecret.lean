module
public import FE.Lists
public import FE.Support
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The shared binary secret of Lemma 3.3, with explicit gate costs.
The statistical replacement of the key-dependent column is made just
once, before all rows, even for an exponentially long list. -/
noncomputable section
namespace CompactFE.Binary
open Cryptography Complexity
open scoped Classical
set_option maxHeartbeats 3200000
variable {q d p S H : ℕ} [NeZero q] {ε δ : ℝ} (μ : Law (ZMod q))

theorem dot_column (k : Str p) (A : Rows q p d) (s : Vec q d) :
    dot (column k A) s = pick k (image A s) := by
  change (∑ j, (∑ i, if k i = 1 then A i j else 0)*s j) = _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases b : k i = 1 <;> simp [b,image,dot]

theorem swap_key (k : Str p) (A : Rows q p d) :
    (small μ A).bind (first μ k) = (large μ (A,column k A)).bind (shift μ) := by
  rw [small,large,Law.bind_bind,Law.bind_bind]
  apply Law.bind_congr
  intro s
  rw [dot_column,swapped]

variable (J : Type) [Fintype J]
def cols (P : Aug q p d) := ((large μ P).bind (shift μ)).iid J
def list := (unif (Str p)).bind fun k => (planted μ k).iid J

theorem compare {X Y Z : Type} [Bits X] [Bits Y] [Bits Z] [Finite Y] [Nonempty Y]
    {M : Law X} {f : X → Law Y} {g : Y → Law Z} {c : ℕ} (cg : Computed g c)
    (hard : Indist (S + Fintype.card J*c) ε (copies J M f) (unif _)) :
    Indist S ε (M.bind fun a => ((f a).bind g).iid J)
      (((unif Y).bind g).iid J) := by
  have t := (cg.parallel J).post hard le_rfl
  rw [copies,Law.bind_bind,unif_fun] at t
  simp only [Law.iid,← Law.pi_bind] at t
  exact t

def overhead (q p d r : ℕ) := r * extra q p + r * work q (p+1) d

theorem common_secret (symm : μ.map Neg.neg = μ)
    (hard : (lwe q d (p+1) μ).DecisionHard H ε)
    (room : S + overhead q p d (Fintype.card J) ≤ H) (pos : 0 ≤ δ)
    (le : (q:ℝ)^d ≤ 4*δ^2*2^p) :
    Indist S (Fintype.card J*ε + δ + Fintype.card J*ε) (list (p := p) μ J) (unif _) := by
  unfold overhead at room
  rw [← add_assoc] at room
  have step (k : Str p) : Indist S (Fintype.card J*ε) ((planted μ k).iid J)
      ((unif (Rows q p d)).bind fun A => cols μ J (A,column k A)) := by
    have h := (compare J (first_cost μ k) (tail_many μ J hard room)).symm
    simp only [uniform_first μ k symm,swap_key] at h
    exact h
  have h₁ : Indist S (Fintype.card J*ε) (list (p := p) μ J)
      ((law (paired (q := q) (p := p) (d := d))).bind (cols μ J)) := by
    rw [law_prod',Law.bind_bind]
    exact Indist.bind _ step
  have h₂ := (extracted pos le).bind_left (cols μ J)
  have h₃ := compare J (shift_cost (p := p) μ) (split_many μ J hard room)
  rw [uniform_shift,← unif_fun] at h₃
  exact (h₁.trans h₂.indist).trans h₃

def generate (k : Str p) (v : Vec q (p+1)) (c : Vec q p) :=
  enc k (cut v).1 (cut v).2 c
def fromErrors (η : Law (Vec q (p+1))) (k : Str p) :=
  η.bind fun v => law (generate k v)
def batch (η : Law (Vec q (p+1))) :=
  (unif (Str p)).bind fun k => (fromErrors η k).iid J

theorem exact_row (k : Str p) : fromErrors (noise μ (p+1)) k = planted μ k := by
  unfold fromErrors planted noise Law.iid
  rw [Law.pi_finCons,Law.bind_bind]
  simp only [Law.map_bind]
  rw [Law.bind_comm]
  apply Law.bind_congr
  intro f
  apply Law.bind_congr
  intro g
  rfl

theorem approximate {η : Law (Vec q (p+1))} (h : Close δ η (noise μ (p+1))) :
    Close (Fintype.card J*δ) (batch J η) (list (p := p) μ J) := by
  apply Close.bind
  intro k
  rw [← exact_row]
  have h₁ : Close δ (fromErrors η k) (fromErrors (noise μ (p+1)) k) := h.bind_left _
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Close.pi (e := fun _ : J => δ) (μ := fun _ => fromErrors η k)
      (ν := fun _ => fromErrors (noise μ (p+1)) k) fun _ => h₁)

def expense (d r : ℕ) (ε : ℝ) :=
  (r:ℝ)*samplingLoss d + ((r:ℝ)*ε + 1/(2:ℝ)^(d*ell d) + (r:ℝ)*ε)

def bounded (d : ℕ) (f : Str (coins d) → Vec (modulus d) p) : Prop :=
  ∀ x, ∃ z : ℤ, |z| ≤ (samples d:ℤ)*(d:ℤ)^2 ∧
    (z : ZMod (modulus d)) = ∑ i, f x i

theorem finite_list (hd : 0 < d) (m : samples d = p+1)
    (hard : (experiment d hd).DecisionHard H ε)
    (room : S + overhead (modulus d) p d (Fintype.card J) ≤ H) :
    ∃ f : Str (coins d) → Vec (modulus d) (p+1),
      Indist S (expense d (Fintype.card J) ε) (batch J (law f)) (unif _) ∧
      Close (samplingLoss d) (law f) (noise (errors d hd) (p+1)) ∧ bounded d f := by
  have hg : ∃ f : Str (coins d) → Vec (modulus d) (p+1),
      Close (samplingLoss d) (law f) (noise (errors d hd) (p+1)) ∧ bounded d f := by
    rw [← m]
    exact ⟨Interval.sampler hd,Interval.residue_good hd,Interval.sum_support hd⟩
  obtain ⟨f,hf,hb⟩ := hg
  refine ⟨f,?_,hf,hb⟩
  have hp : 3*(d*ell d) ≤ p := by unfold samples at m; ring_nf at m; omega
  have low : (lwe (modulus d) d (p+1) (errors d hd)).DecisionHard H ε := by
    rw [← m]; exact hard
  have c : (modulus d:ℝ)^d ≤ 4*(1/(2:ℝ)^(d*ell d))^2*2^p := by
    rw [modulus,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm (ell d) d]
    exact le_trans (by linarith [show 0 < (2:ℝ)^(d*ell d) by positivity])
      (Pke.two_mul_two_pow_le hp)
  exact (approximate _ J hf).indist.trans
    (common_secret _ J (symmetric hd) low room (by positivity) c)
end CompactFE.Binary
