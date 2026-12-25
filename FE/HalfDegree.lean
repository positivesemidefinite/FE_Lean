module
public import FE.Binomial
@[expose] public section


/-! The two terms in (U.7) containing a visible coefficient halve
the largest binomial index. The coefficient functions depend only
on the visible bit and the visible residue. -/
noncomputable section
namespace CompactFE.Modular
open Pke Finset
open scoped Classical
set_option maxHeartbeats 2600000
variable {q l k r : ℕ} [NeZero q] {f g : ZMod q → F2}

def Degree (r : ℕ) (f : ZMod q → F2) :=
  ∃ c : ℕ → F2, ∀ x, f x = ∑ i ∈ range (r+1), c i * B i x

namespace Degree
theorem single (h : k ≤ r) : Degree r (B (q := q) k) := by
  refine ⟨fun i => if i = k then 1 else 0,fun x => ?_⟩
  simp [ite_mul,mem_range,h]

theorem add (h : Degree r f) (j : Degree r g) : Degree r fun x => f x + g x := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := j
  exact ⟨fun i => a i + b i,by simp [ha,hb,add_mul,sum_add_distrib]⟩

theorem scalar (h : Degree r f) (a : F2) : Degree r fun x => a * f x := by
  obtain ⟨c,hc⟩ := h
  exact ⟨fun i => a*c i,by simp [hc,mul_sum,mul_assoc]⟩

theorem sum {J : Type} (s : Finset J) (G : J → ZMod q → F2) (h : ∀ i ∈ s, Degree r (G i)) :
    Degree r fun x => ∑ i ∈ s, G i x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem translated (e : q = 2^l) (lt : k < q) (le : k ≤ r) (z : ZMod q) :
    Degree r fun x => B k (x+z) := by
  simp only [addition e lt]
  apply Degree.sum (antidiagonal k) (fun j x => B j.1 x * B j.2 z)
  intro j hj
  have eq := mem_antidiagonal.mp hj
  simp only [mul_comm _ (B j.2 z)]
  exact (single (by omega : j.1 ≤ r)).scalar _
end Degree

def leftover (k : ℕ) (σ : F2) (z x : ZMod q) :=
  (1-σ)*low k (x+z) (-z) + σ*high k z (x-z)

theorem half_degree (e : q = 2^l) (lt : k < q) (σ : F2) (z : ZMod q) :
    Degree (k/2) (leftover k σ z) := by
  apply Degree.add <;> apply Degree.scalar
  · unfold low
    apply Degree.sum _ (fun (j : ℕ × ℕ) x => B j.1 (x+z) * B j.2 (-z))
    intro j hj
    have le := (mem_filter.mp hj).2
    rw [show (fun x => B j.1 (x+z) * B j.2 (-z)) = fun x => B j.2 (-z) * B j.1 (x+z) by
      funext x; ring]
    exact (Degree.translated e (by omega) le _).scalar _
  · unfold high
    apply Degree.sum _ (fun (j : ℕ × ℕ) x => B j.1 z * B j.2 (x-z))
    intro j hj
    obtain ⟨ha,hb⟩ := mem_filter.mp hj
    have sum := mem_antidiagonal.mp ha
    simp only [sub_eq_add_neg]
    exact (Degree.translated e (by omega : j.2 < q) (by omega) _).scalar _

theorem halve (e : q = 2^l) (lt : k < q) :
    ∃ c : ℕ → F2 → ZMod q → F2, ∀ σ η z β, β = liftBit σ * η - z →
    σ*B k η = low k (η-β) β + ∑ i ∈ range (k/2+1), c i σ z * B i η := by
  choose c hc using fun σ z => half_degree e lt σ z
  refine ⟨fun i σ z => c σ z i,?_⟩
  intro σ η z β link
  rw [round e lt σ η z β link,add_assoc,← hc]
  rfl
end CompactFE.Modular
