module
public import FE.HintCode
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Equation (3.6). Translating all coefficients uses only the proposed
labels and the first bit. At a real row the result admits a second
description which depends only on the active labels. -/
noncomputable section
namespace CompactFE.Hint
open Cryptography Complexity ThreeXors.Paper Binary
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {q d p n r : ℕ} [NeZero q] [NeZero n] (e : Fin p ↪ Fin n)
abbrev Random (n : ℕ) := (Pos n × F2) → F2
def arrange : Random n ≃ Labels n :=
  ⟨fun y i a j => y ((i,j),a),fun z v => z v.1.1 v.2 v.1.2,fun _ => rfl,fun _ => rfl⟩

def x (θ : F2) (k : Str p) (i : Fin n) :=
  if h : ∃ t, e t = i then k h.choose else if i = 0 then θ else 0
theorem head (skip : ∀ t, e t ≠ 0) (θ : F2) (k : Str p) : x e θ k 0 = θ := by
  simp [x,skip]
theorem tail (θ : F2) (k : Str p) : project e (x e θ k) = k := by
  funext t
  have h : ∃ a, e a = e t := ⟨t,rfl⟩
  simp only [project,x,dif_pos h,e.injective h.choose_spec]

def move (q : ℕ) (θ : F2) (y : Random n) (j : Pos n) : Row q p :=
  if h : ∃ t, e t = j.1 then
    (fun t => if t = h.choose then center q (y (j,0)) - center q (y (j,1)) else 0,
      center q (y (j,0)))
  else (0,center q (y (j,if j.1 = 0 then θ else 0)))

theorem moved (θ : F2) (k : Str p) (y : Random n) (j : Pos n) :
    (move e q θ y j).2 - pick k (move e q θ y j).1 =
      center q (y (j,x e θ k j.1)) := by
  by_cases h : ∃ t, e t = j.1
  · simp only [move,x,dif_pos h,pick]
    rw [Finset.sum_eq_single h.choose]
    · rcases Pke.F2.eq_zero_or_one (k h.choose) with hk|hk <;> simp [hk]
    · intro t _ ht; simp [ht]
    · simp
  · simp [move,x,h,pick]

def active (v : Str n) (y : Random n) (j : Pos n) := y (j,v j.1)
def clean (f : Str r → Vec q (p+1)) (ω : Side q p r (Pos n)) (v : Str n) (y : Random n) :=
  issued f ω + addBits p q (active v y)
def change (q r : ℕ) (θ : F2) (y : Random n) : Side q p r (Pos n) :=
  (0,fun j => (0,(move e q θ y j).1))

theorem pick_add (k : Str p) (c c' : Vec q p) :
    pick k (c+c') = pick k c + pick k c' := by
  simp only [pick,← Finset.sum_add_distrib,Pi.add_apply]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

theorem affine (f : Str r → Vec q (p+1)) (θ : F2) (y : Random n) (ω : Side q p r (Pos n)) :
    issued f ω + move e q θ y =
      clean f (ω + change e q r θ y) (x e θ (ω + change e q r θ y).1) y := by
  funext j
  apply Prod.ext
  · simp [clean,change,issued,addBits,offset,generate,Binary.enc]
  · simp only [clean,change,issued,addBits,offset,generate,Binary.enc,Pi.add_apply,
      Prod.fst_add,Prod.snd_add,add_zero,active,pick_add]
    rw [← moved]
    abel

theorem clean_read (i : ℕ) (hi : 1 ≤ i)
    {f : Str (coins (4^i)) → Vec (modulus (4^i)) (p+1)} (hf : bounded (4^i) f)
    (ω : Side (modulus (4^i)) p (coins (4^i)) (Pos n)) (v : Str n)
    (y : Random n) (j : Pos n) :
    read ω.1 (clean f ω v y j) = active v y j := by
  obtain ⟨z,hz,he⟩ := hf (ω.2 j).1
  have hq : 4 ∣ modulus (4^i) := by
    rw [Interval.power_mod]
    exact dvd_trans (dvd_pow_self _ (by omega : i ≠ 0)) (dvd_pow_self _ (by decide : 8 ≠ 0))
  have hs : 8*|z| < (modulus (4^i):ℤ) := by
    have hh := Interval.magnitude i hi
    have ht : 8*((samples (4^i):ℤ)*((4^i:ℕ):ℤ)^2) < (modulus (4^i):ℤ) := by exact_mod_cast hh
    omega
  have h := total ω.1 (f (ω.2 j).1) (ω.2 j).2
  simp only [read,clean,issued,addBits,offset,Pi.add_apply,Prod.fst_add,Prod.snd_add,add_zero]
  rw [add_sub_right_comm]
  change Modular.D ((generate _ _ _).2 - pick ω.1 (ω.2 j).2 + _) = _
  rw [h,← he]
  exact read_center hq hs _
end CompactFE.Hint
