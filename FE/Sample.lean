module
public import FE.Gaussian
public import FE.Masks
@[expose] public section


noncomputable section
namespace CompactFE
open Cryptography Complexity
open scoped Classical
variable {d : ℕ}

def samplingLoss (d : ℕ) :=
  (samples d : ℝ) * (4*(1/2:ℝ)^(d^2)) + 1/(2:ℝ)^(2*d)

def window (d : ℕ) : Finset (Reply d) :=
  Finset.univ.filter fun e => ∀ i, e i ∈ clip d

theorem window_card (d : ℕ) : (window d).card ≤ (2*d^2+1)^samples d := by
  let g := fun x : Fin (samples d) → (clip d) => fun i => (x i).val
  have h : window d ⊆ Finset.univ.image g := by
    intro x hx
    exact Finset.mem_image.mpr ⟨fun i => ⟨x i, (Finset.mem_filter.mp hx).2 i⟩,
      Finset.mem_univ _,rfl⟩
  apply (Finset.card_le_card h).trans
  apply Finset.card_image_le.trans
  rw [Finset.card_univ,Fintype.card_pi_const,Fintype.card_coe]
  exact Nat.pow_le_pow_left (clip_size d) _

theorem window_loss (hd : 0 < d) :
    ((errors d hd).iid (Fin (samples d))).pr (· ∉ window d) ≤
    (samples d:ℝ) * (4*(1/2:ℝ)^(d^2)) := by
  let μ := (errors d hd).iid (Fin (samples d))
  have h (i : Fin (samples d)) : μ.pr (fun x => x i ∉ clip d) ≤ 4*(1/2:ℝ)^(d^2) := by
    rw [show μ = Law.pi (fun _ : Fin (samples d) => errors d hd) from rfl,
        Law.pr_pi_apply (fun _ : Fin (samples d) => errors d hd) i (fun z : ZMod (modulus d) => z ∉ clip d)]
    exact finite_tail hd
  simpa [window] using μ.pr_exists_le_card_mul_const (E := fun i x => x i ∉ clip d) h

/-- An information-theoretic finite seed of exactly the prescribed length.
Selecting the embedding by cardinality does not establish uniform efficiency. -/
theorem finite_sample (hd : 0 < d) :
    ∃ f : Str (coins d) → Reply d, Close (samplingLoss d)
      (law f) ((errors d hd).iid (Fin (samples d))) := by
  obtain ⟨f,h⟩ := round_law (Ω := Str (coins d))
    ((errors d hd).iid (Fin (samples d))) (window d)
  refine ⟨f,h.symm.mono (add_le_add (window_loss hd) ?_)⟩
  have hc := (window_card d).trans (Nat.le_pow_clog (by decide : 1 < 2) _)
  rw [show Fintype.card (Str (coins d)) = 2^coins d from by simp [Str,F2,ZMod.card],
      Nat.cast_pow, Nat.cast_ofNat, coins, pow_add]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

abbrev Secret (d : ℕ) := Fin d → ZMod (modulus d)
def binary {d : ℕ} (z : ZMod (modulus d)) : Str (ell d) :=
  fun i => (z.val / 2^i.val : ℕ)

theorem binary_bijective (d : ℕ) : Function.Bijective (binary (d := d)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by rw [ZMod.card,Fintype.card_pi_const,ZMod.card]; rfl⟩
  intro u v h
  apply ZMod.val_injective
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi : i < ell d
  · have eq := congrArg (ZMod.val (n := 2)) (congrFun h ⟨i,hi⟩)
    simp only [binary, ZMod.val_natCast] at eq
    rw [eq]
  · have hm : modulus d ≤ 2^i := Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)
    rw [Nat.div_eq_of_lt (u.val_lt.trans_le hm),Nat.div_eq_of_lt (v.val_lt.trans_le hm)]


/-- Parse the first d consecutive blocks as little-endian secrets.
The remaining bits are the sampler seed. -/
def seedEquiv (d : ℕ) : Str (shortSeed d) ≃ Secret d × Str (coins d) :=
  let split : Str (shortSeed d) ≃ Str (d * ell d) × Str (coins d) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl F2)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  let parse : Str (d * ell d) ≃ (Fin d → Str (ell d)) :=
    ⟨fun f i j => f (finProdFinEquiv (i,j)),
      fun f i => f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2,
      fun f => funext fun i => congrArg f (finProdFinEquiv.apply_symm_apply i),
      fun f => by funext i j; simp⟩
  let read := Equiv.ofBijective _ (binary_bijective d)
  split.trans ((parse.trans (Equiv.arrowCongr (Equiv.refl (Fin d)) read.symm)).prodCongr
    (Equiv.refl _))

theorem wire_seed (d : ℕ) : IsProj (seedEquiv d) := by
  rintro (⟨i,j⟩|⟨i,_⟩)
  · let h : Fin (ell d) :=
      ⟨j.val, lt_of_lt_of_eq j.isLt (show Nat.clog 2 (2 ^ ell d) = ell d from Nat.clog_pow _ _ (by decide))⟩
    refine Or.inl ⟨⟨finSumFinEquiv (.inl (finProdFinEquiv (i,h))),()⟩,?_⟩
    funext x
    let read := Equiv.ofBijective _ (binary_bijective d)
    let w : Str (ell d) := fun j => x (finSumFinEquiv (.inl (finProdFinEquiv (i,j))))
    exact (congrFun (read.apply_symm_apply w) h).symm
  · exact Or.inl ⟨⟨finSumFinEquiv (.inr i),()⟩,rfl⟩

def raw (f : Str (coins d) → Reply d) (A : PublicMatrix d) (x : Str (shortSeed d)) :=
  A.mulVec (seedEquiv d x).1 + f (seedEquiv d x).2

def publicLaw (f : Str (coins d) → Reply d) :=
  (unif (PublicMatrix d)).bind fun A => law fun x => (A,raw f A x)

theorem publicLaw_close (hd : 0 < d) (f : Str (coins d) → Reply d) {δ : ℝ}
    (h : Close δ (law f) ((errors d hd).iid (Fin (samples d)))) :
    Close δ (publicLaw f) (experiment d hd).sample := by
  simp only [publicLaw, experiment, lwe, NoisyEquations.sample, NoisyEquations.planted, Law.bind_map]
  apply Close.bind (unif (PublicMatrix d))
  intro A
  unfold raw
  rw [law_equiv (seedEquiv d) (fun z => (A,A.mulVec z.1 + f z.2)),law_prod]
  exact Close.bind (unif (Secret d)) fun s => h.map fun e => (A,A.mulVec s + e)

theorem publicLaw_secure (hd : 0 < d) {S : ℕ} {ε : ℝ}
    (h : (experiment d hd).DecisionHard S ε) :
    ∃ f : Str (coins d) → Reply d, Indist S (samplingLoss d + ε)
      (publicLaw f) ((unif (PublicMatrix d)).prod (unif (Reply d))) := by
  obtain ⟨f,hf⟩ := finite_sample hd
  exact ⟨f,(publicLaw_close hd f hf).indist.trans h⟩

end CompactFE
