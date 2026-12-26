module
public import FE.Method
public import FE.Schedule
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A job for the sender and a separate job for each circuit. Neither
the public code nor any job depends on the number of issuances, observer
time or an upper bound on the other circuits. -/
noncomputable section
namespace CompactFE.Dynamic
open Complexity Cryptography ThreeXors.Paper Target Filter Shared Programs
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 3200000
variable {κ c₀ a₀ z : ℕ} {u : ℚ} {sel : Bool} {ρ : ℝ}

structure Construction (κ c₀ : ℕ) (u : ℚ) (sel : Bool) where
  short : ∀ i, Draw (shortDim u i)
  long : ∀ i, Draw (longDim u sel i)
  sender : ∀ i : Index, Method κ c₀ (make (short i) (long i) i.2 i.1).seed
  reader : ∀ (i : Index) (f : Query i.2), Method κ c₀ ((make (short i) (long i) i.2 i.1).reader f)

namespace Construction
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)
def core (i : Index) := make (D.short i) (D.long i) i.2 i.1
def publicJob (i : Index) : Printed (D.core i).sender := (D.core i).publish ((D.sender i).print O)
def keyJob (i : Index) (f : Query i.2) : Printed ((D.core i).reader f) := (D.reader i f).print O
def family : Family u sel where
  width i := (D.publicJob O i).width
  code i := (D.core i).code (D.publicJob O i) (D.keyJob O i)
  evaluates _ := rfl
  uniformMatrix _ := rfl
  publicMap i := ⟨(D.short i).sampler,(D.short i).fits,rfl⟩

/-- Security requested from the inner obfuscator, separately from
the size of tests on the public LWE generator. -/
def power (u : ℚ) (i : Index) := 6*b u i
def scale (u : ℚ) (i : Index) := Nat.clog 2 (power u i)

structure Scales : Prop where
  sender : ∀ i, (D.sender i).scale (scale u i) (b u i)
  reader : ∀ i f, (D.reader i f).scale (scale u i) (b u i)

structure Inner (z : ℕ) (ρ : ℝ) (cutoff : ℕ) (i : Index) (N : ℕ) : Prop where
  sender : (D.sender i).conditions O z (scale u i) (b u i) (power u i) ρ cutoff
  reader : ∀ f, querySize f ≤ N →
    (D.reader i f).conditions O z (scale u i) (b u i) (power u i) ρ cutoff

variable {O : Obf κ c₀ a₀}
theorem simultaneous (obf : ObfuscationWorks κ c₀ a₀ z O) (hs : D.Scales) (i : Index)
    {q : ℕ} (R : Pub u (D.family O).width i → Ingredients.Requests (Query i.2) (Key i) q) :
    let I := ((D.family O).code i).scheme
    (I.setup.ex fun w => I.failure w.1 w.2 (R w.1)) ≤ (q+1:ℝ)*Job.error (scale u i) :=
  (D.core i).simultaneous (D.publicJob O i) (D.keyJob O i)
    (by unfold Job.error; positivity) ((D.core i).publish_correct ((D.sender i).correct_le obf (hs.sender i)))
    (fun f => (D.reader i f).correct_le obf (hs.reader i f)) R

theorem correct (obf : ObfuscationWorks κ c₀ a₀ z O) (hs : D.Scales)
    (tag : Superlog fun i => a u (i,0)) : Correct (D.family O) := by
  intro c e
  have large : Superlog fun i => 2^scale u (i,0) := by
    intro g
    filter_upwards [tag g] with i hi
    apply hi.trans
    apply Nat.pow_le_pow_right (by decide)
    exact le_trans (show a u (i,0) ≤ power u (i,0) by unfold power b; omega)
      (Nat.le_pow_clog (by decide) _)
  have he := (inv_superlog large).poly_mul (m := fun i => (i+2)^c+1) (by fun_prop)
  filter_upwards [(negligible_def.mp he) e] with i hi
  intro n _ q hq R _
  refine (D.simultaneous obf hs (i,n) R).trans ?_
  rw [Nat.cast_add,Nat.cast_one,abs_of_nonneg (by positivity)] at hi
  refine le_trans ?_ hi
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hq 1 : (q:ℝ)+1 ≤
    (((i+2)^c:ℕ):ℝ)+1) (by unfold Job.error; positivity)

theorem finite (obf : ObfuscationWorks κ c₀ a₀ z O) (hs : D.Scales)
    (i : Index) {Q S N B c : ℕ} {γ ζ : ℝ} (small : S ≤ 2^power u i) 
    {cutoff : ℕ} (hyp : D.Inner O z ρ cutoff i N) (lwe : Method.From ρ cutoff)
    (sup : (D.core i).Supplies Q S N B c γ ζ)
    (A : Observer (PublicMatrix (shortDim u i)) (Str ((D.family O).width i))
      i.2 (b u i) (k u sel i) i.1 (Query i.2) BitsOut)
    (cost : (D.core i).Cost (D.publicJob O i) (D.keyJob O i) A Q S N) :
    let I := ((D.family O).code i).scheme
    let Δ := |accept queryEval A false I.real - accept queryEval A true I.real|
    let L := loss (a u i) (b u i) Q (Job.error (scale u i))
      (Job.loss (b u i) (scale u i) (power u i)) γ (Concrete.missingLoss (b u i) ζ)
    let R := i.2*Concrete.maskingLoss Q i.1 ζ + Q*Concrete.tableLoss (i.2+2) N N ζ
    Δ ≤ 2*L + 2^(2*i.2+1)*R + (Q.choose 2:ℝ)/2^i.1 ∧
    (∀ v, (∀ pk, Announces v (A pk)) → Δ ≤ 2*L + 2*R + (Q.choose 2:ℝ)/2^i.1) := by
  have pub := (D.sender i).private_le obf (hs.sender i) hyp.sender lwe
  have keys (f) (hf : querySize f ≤ N) := (D.reader i f).private_le obf (hs.reader i f)
    (hyp.reader f hf) lwe
  exact (D.core i).bounds (D.publicJob O i) (D.keyJob O i) A sup cost
    ((D.core i).publish_correct ((D.sender i).correct_le obf (hs.sender i)))
    ((D.core i).publish_private (fun x y eq => Indist.mono (pub x y eq) small le_rfl))
    (fun f hf x y eq => Indist.mono (keys f hf x y eq) small le_rfl)
    (by unfold Job.loss Job.error; positivity)
end Construction
end CompactFE.Dynamic
