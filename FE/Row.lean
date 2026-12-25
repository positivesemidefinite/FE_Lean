module
public import FE.Column
@[expose] public section


/-! Row algebra and joint distributional identities in (3.4) and (3.5).
The two independently sampled error vectors are exchanged coordinate
by coordinate, according to the same binary key in every row. -/
noncomputable section
namespace CompactFE.Binary
open Cryptography Complexity
open scoped Classical
set_option maxHeartbeats 2400000
variable {q d p : ℕ} [NeZero q]
abbrev Row (q p : ℕ) := Vec q p × ZMod q

theorem symmetric (hd : 0 < d) :
    (errors d hd).map Neg.neg = errors d hd := by
  symm
  apply Law.eq_map_of_mass_equiv (Equiv.neg _)
  intro x
  have he : fibre d (-x) = fibre d x := by
    unfold fibre
    rw [← (Equiv.neg ℤ).tsum_eq (fun z : ℤ =>
      if (z:ZMod (modulus d)) = -x then weight d z else 0)]
    simp [weight]
  simp [errors,Law.mass_ofFinset,he]

def sign (k : Str p) (e : Vec q p) : Vec q p := fun i => if k i = 1 then -e i else e i
def exch (k : Str p) (v : Vec q p × Vec q p) : Vec q p × Vec q p :=
  (fun i => if k i = 1 then v.1 i else v.2 i,fun i => if k i = 1 then v.2 i else v.1 i)

variable (μ : Law (ZMod q)) (k : Str p)
abbrev noise (μ : Law (ZMod q)) (p : ℕ) := μ.iid (Fin p)

theorem signed (symm : μ.map Neg.neg = μ) : (noise μ p).map (sign k) = noise μ p := by
  let f := fun (i : Fin p) (z : ZMod q) => if k i = 1 then -z else z
  have h (i) : μ.map (f i) = μ := by
    by_cases b : k i = 1
    · simpa only [f,b,if_true] using symm
    · simp [f,b]
  exact (Law.pi_map (fun _ : Fin p => μ) f).symm.trans (congrArg Law.pi (funext h))

theorem exchange : ((noise μ p).prod (noise μ p)).map (exch k) =
    (noise μ p).prod (noise μ p) := by
  let e : (Vec q p × Vec q p) ≃ (Vec q p × Vec q p) :=
    ⟨exch k,exch k,fun z => by ext i <;> by_cases b : k i = 1 <;> simp [exch,b],
      fun z => by ext i <;> by_cases b : k i = 1 <;> simp [exch,b]⟩
  apply Eq.symm
  apply Law.eq_map_of_mass_equiv e
  intro z
  simp only [Law.mass_prod,noise,Law.iid,Law.mass_pi,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases b : k i = 1 <;> simp [e,exch,b,mul_comm]

def mix (w f : Vec q p) (g : ZMod q) : Row q p :=
  (w+f,pick k w + (∑ i, if k i = 1 then 0 else f i) + g)

def enc (k : Str p) (e : Vec q p) (g : ZMod q) (c : Vec q p) : Row q p :=
  (c,pick k c + (∑ i, e i) + g)

theorem mix_uniform (w f : Vec q p) (g : ZMod q) :
    mix k w f g = enc k (sign k f) g (w+f) := by
  unfold mix enc
  congr 2
  simp only [pick,sign,← Finset.sum_add_distrib,Pi.add_apply]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

def planted := (noise μ p).bind fun f => μ.bind fun g => law (enc k f g)
def first (w : Vec q p) := (noise μ p).bind fun f => μ.map fun g => mix k w f g
def shift (z : Row q p) := (noise μ p).map fun e => z + (e,∑ i, e i)

theorem uniform_first (symm : μ.map Neg.neg = μ) :
    (unif (Vec q p)).bind (first μ k) = planted μ k := by
  unfold first planted
  rw [Law.bind_comm]
  conv_rhs => rw [← signed μ k symm,Law.map_bind]
  apply Law.bind_congr
  intro f
  simp only [Law.map, mix_uniform]
  rw [Law.bind_comm]
  apply Law.bind_congr
  intro g
  exact law_comp (law_add_right f) (enc k (sign k f) g)

theorem uniform_shift : (unif (Row q p)).bind (shift μ) = unif _ := by
  unfold shift Law.map
  rw [Law.bind_comm]
  change ((noise μ p).bind fun e => law fun z : Row q p => z + (e,∑ i,e i)) = _
  simp [law_add_right]

theorem mix_swap (x : Vec q p) (z : Vec q p × Vec q p) (g : ZMod q) :
    mix k (x+(exch k z).1) (exch k z).2 g =
      (x+z.2,pick k x + g) + (z.1,∑ i, z.1 i) := by
  apply Prod.ext
  · funext i
    by_cases b : k i = 1 <;> simp [mix,exch,b] <;> abel
  · change pick k _ + _ + g = pick k x + g + ∑ i, z.1 i
    rw [add_right_comm (pick k x) g]
    congr 1
    simp only [pick,← Finset.sum_add_distrib,Pi.add_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases b : k i = 1 <;> simp [exch,b]

def plain (x : Vec q p) := (noise μ p).map (fun e => x+e)
def full (x : Vec q p) (y : ZMod q) :=
  (noise μ p).bind fun f => μ.map fun g => (x+f,y+g)

theorem swapped (x : Vec q p) :
    (plain μ x).bind (first μ k) = (full μ x (pick k x)).bind (shift μ) := by
  let P := (noise μ p).prod (noise μ p)
  let a := fun z : Vec q p × Vec q p => μ.map fun g => mix k (x+z.1) z.2 g
  change P.bind a = _
  have h : P.map (exch k) = P := exchange μ k
  rw [← h,Law.map_bind]
  simp only [a,mix_swap,full,Law.map_bind]
  change ((noise μ p).bind fun e => (noise μ p).bind fun f =>
    μ.map fun g => (x+f,pick k x + g) + (e,∑ i,e i)) = _
  rw [Law.bind_comm,Law.bind_bind]
  apply Law.bind_congr
  intro f
  simp only [Law.map]
  rw [Law.bind_comm]
  rfl
end CompactFE.Binary
