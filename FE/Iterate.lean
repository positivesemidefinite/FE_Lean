module
public import FE.TeamCost
@[expose] public section


/-! Full iteration of the binomial identity, with separate bounds for
the number of cylinder intersections and the local circuit size. -/
noncomputable section
namespace CompactFE.Modular
open Pke LearningDnf LearningDnf.ManyKeys Finset
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 4200000
variable {q K T f μ t l s i r k : ℕ} [NeZero q] [NeZero T]

def terms (q t : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => q^(t+t)+q*terms q t r
def gates (q w : ℕ) : ℕ → ℕ
  | 0 => w
  | r+1 => q*(gates q w r+1)

namespace Teams
variable (A : Teams K q T f μ t l s)

theorem iterate (e : q = 2^l) (ir : i+r = l) (hk : k < 2^r)
    (σ : Ref K q T f μ) (ready : A.Ready i σ) :
    ∃ R : Ref K q T f μ, LocalCirc R (gates q (work q s l) r) ∧
    ∀ S p, IsCylinderSum (terms q t r) (fun y =>
      σ S y (A.digest y p) * B k (A.η S p y) + R S y (A.digest y p)) := by
  induction r generalizing i k σ with
  | zero =>
    simp only [pow_zero] at hk
    have k0 : k = 0 := by omega
    have il : i = l := by omega
    subst i k
    refine ⟨σ,.pi fun y => .pi fun v => (ready.price y v).localCirc,fun S p => ?_⟩
    simp [B,CharTwo.add_self_eq_zero]
    exact .zero
  | succ r ih =>
    have lt : k < q := hk.trans_le (e ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    obtain ⟨c,hc⟩ := halve e lt
    have le : k/2+1 ≤ q := by omega
    have next (j : Fin (k/2+1)) : j.val < 2^r := by
      rw [pow_succ] at hk
      omega
    choose R hr small using fun j : Fin (k/2+1) =>
      ih (i := i+1) (by omega) (next j) _ (A.advance (by omega) ready (c j.val))
    refine ⟨fun S => ∑ j, R j S,?_,fun S p => ?_⟩
    · apply (LocalCirc.sum univ fun j _ => hr j).mono
      rw [card_univ,Fintype.card_fin,gates]
      exact Nat.mul_le_mul_right _ le
    have first := pair (A.blind S p) (A.next_blind (by omega : i+1 ≤ l) σ ready.depends S p)
      (fun a b => low k (a-b) b)
    have rest := (IsCylinderSum.sum univ fun j _ => small j S p).mono
      (show (univ : Finset (Fin (k/2+1))).card * terms q t r ≤ q * terms q t r by
        rw [card_univ,Fintype.card_fin]; exact Nat.mul_le_mul_right _ le)
    apply (first.add rest).congr
    intro y
    rw [hc _ _ (A.z i σ S y (A.digest y p)) (A.β i σ S p y) rfl]
    beta_reduce
    rw [← Fin.sum_univ_eq_sum_range,Finset.sum_apply,Finset.sum_apply,sum_add_distrib,add_assoc]

include A in
theorem decode (e : q = 2^l) :
    Nonempty (Identity K q T f μ (q * terms q t l)
      (Nat.clog 2 (q * (gates q (work q s l) l + 1)))) := by
  choose c hc using fun z : ZMod q => basis (fun x => D (z+x))
  choose R hr small using fun j : Fin q =>
    A.iterate (i := 0) (r := l) e (zero_add _) (j.isLt.trans_le e.le) _
      (A.start fun z => c z j)
  refine ⟨⟨A.digest,fun S => ∑ j, R j S,?_,fun S p => ?_⟩⟩
  · apply (LocalCirc.sum univ fun j _ => hr j).mono
    rw [card_univ,Fintype.card_fin]
    exact Nat.le_pow_clog (by decide) _
  apply ((IsCylinderSum.sum univ fun j _ => small j S p).mono (by simp)).congr
  intro y
  have eq := hc (A.read 0 S y (A.digest y p)) (A.η S p y)
  have link : A.read 0 S y (A.digest y p) + A.η S p y = total S p y := by unfold η; ring
  change D (total S p y) + _ = _
  rw [link] at eq
  beta_reduce
  rw [eq,expand,Finset.sum_apply,Finset.sum_apply,sum_add_distrib]

end Teams
end CompactFE.Modular
