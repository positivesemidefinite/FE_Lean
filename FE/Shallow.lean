module
public import FE.WeakLaw
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! No assumption of a shallow weak PRF. The quantitative conclusion
is the one consumed by the general construction of the obfuscator. -/
noncomputable section
namespace CompactFE.Weak
open Cryptography Complexity ThreeXors.Paper Binary Filter
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {p W D B N S : ℕ} {ρ : ℝ}

theorem from_list (i : ℕ) (hi : 1 ≤ i) (hp : 0 < p)
    {f : Str (coins (4^i)) → Vec (modulus (4^i)) (p+1)}
    (hf : bounded (4^i) f) (security : ForLists (4^i) p B f)
    (rows : 4*N+3 ≤ B/16) (pos : 0 < S) (size : S ≤ 2^(B/4))
    (depthBound : width (modulus (4^i)) p ≤ 2^D)
    (lengthBound : length (modulus (4^i)) p ≤ 2^W)
    (widthBound : (width (modulus (4^i)) p + 1)^2 ≤ 2^W) :
    ShallowWeakPRFExists N W D S (1/S) := by
  let q := modulus (4^i)
  let t := 2^(4*N+3)
  let a : Fin p := ⟨0,hp⟩
  let Ω := Coins q p (coins (4^i)) (Fin t)
  let G := fun w : Ω => shown a f w
  have cmp := security (Fin t) (by rw [Fintype.card_fin]; exact Nat.pow_le_pow_right (by decide) rows)
  have sec : PseudorandomGiven (law fun w : Ω => (G w,w.2)) S (1/S) := by
    have r := pads a f cmp (Nat.add_le_add_right size _)
    have h : PseudorandomGiven (law fun w : Ω => (G w,w.2)) S
        (1/(2:ℝ)^(B/4)/2+1/(2:ℝ)^(B/4)/2) := by
      unfold PseudorandomGiven
      rw [law_prod (fun z : Ω × Str t => (shown a f z.1,z.2))] at r
      exact r
    exact h.mono le_rfl (by rw [add_halves]; exact
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast size))
  have ok (ω : Ω) (j : Fin t) :
      Modular.D (∑ l, Modular.residue (G ω j l (ω.1.1 l))) = ω.2 j :=
    true_key a i hi hf ω.1.1 (ω.1.2 j).1 (ω.1.2 j).2 (ω.2 j)
  have h := depth depthBound widthBound
  exact ⟨p,(by unfold length at lengthBound; omega),_,lengthBound,_,h.1,h.2,
    weak (fun w : Ω => w.1.1) G (fun w => w.2) ok sec⟩

def resources (d : ℕ) :=
  length (d^8) (samples d-1) + (width (d^8) (samples d-1)+1)^2
theorem resources_poly : Shared.PolyBounded resources := by
  unfold resources length width samples ell
  fun_prop

theorem shallow_from_lwe (hr : 0 < ρ) (hr' : ρ < 1) (lwe : Assumption21 ρ) :
    ∃ c : ℕ, ∀ᶠ i : ℕ in atTop, ∀ N D W β : ℕ,
      c*(i+1) ≤ D → D ≤ W → 4*N+3 ≤ level ρ (4^i)/16 → β ≤ level ρ (4^i)/4 →
        ShallowWeakPRFExists N W D (2^β) (1/(2:ℝ)^β) := by
  obtain ⟨a,ha⟩ := Shared.polyBounded_iff_le_pow.mp resources_poly
  refine ⟨2*a,?_⟩
  filter_upwards [list_from_lwe hr hr' lwe,eventually_ge_atTop 1] with i hi hi'
  intro N D W β hlo hle hhi hb
  obtain ⟨hp,f,hf,hs⟩ := hi
  have r : resources (4^i) ≤ 2^D := by
    apply (ha _).trans
    have e : 4^i + 2 ≤ 2^(2*(i+1)) := by
      rw [pow_mul,pow_succ]; norm_num
      have : 0 < 4^i := by positivity
      omega
    apply (Nat.pow_le_pow_left e _).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  have w := r.trans (Nat.pow_le_pow_right (by decide) hle)
  unfold resources at r w
  rw [← Interval.power_mod] at r w
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_pow]
  refine from_list i hi' hp hf hs hhi (by positivity) (Nat.pow_le_pow_right (by decide) hb) ?_ ?_ ?_
  · nlinarith
  · omega
  · omega
end CompactFE.Weak
