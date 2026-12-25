module
public import FE.Comparison
@[expose] public section


/-! Composition of both comparisons. Repeated identifiers are charged
once for the difference between the two experiments. -/
noncomputable section
namespace CompactFE.Programs
open Cryptography Complexity Dialogue
open scoped Classical
variable {n a b k l Q S : ℕ} {F Y M W T U V : Type} {η ε γ δ α β : ℝ}
variable (D : Programs n a b k l F Y M W T U V)
variable (A : Observer M U n b k l F V)
variable [Finite W] [Nonempty W]
abbrev Pairing (n : ℕ) := Str n × Str n

def fiber (Q : ℕ) (m : M) (u : U) (t : Str b) (v : Pairing n) (z : Active n k) :=
  Dialogue.compile D.eval v (t,z) (A (m,u)) false Q

def literalPost (p : Siblings b k) (t : Str b) (j : IDs Q l) :=
  fun h => D.post p t (j h)

def tables (f : F) := law (D.garble f)

theorem by_pair (m : M) (t : Str b) (p : Siblings b k) (u : U) (j : IDs Q l) (i : Bool) :
    (unif (Bundle n k)).ex (D.doneAt A i m t p u j) =
    ∑ v : Pairing n, Literals.actual D.P j (D.fiber A Q m u t v) D.tables
      (D.literalPost p t j) (side i v) := by
  unfold doneAt watch
  simp only [partition, true_or, and_self, if_true, Option.isSome_none, Law.ex_sum]
  rfl

variable [Bits T]
structure Private (S Q : ℕ) (α β : ℝ) (sim : F → Y → Law (T × Active n k)) : Prop where
  hidden : ∀ j : IDs Q l, Function.Injective j →
    Pseudorandom (law (CompactFE.hidden (n := n) D.P j)) S (n*α)
  garble : ∀ x f, Indist S β (Literals.selected D.tables x f) (sim f (D.eval f x))
  maskCost : ∀ (j : IDs Q l), Function.Injective j → ∀ m u t p v z i,
    Testable S (fun pad => Literals.rows D.P j (D.fiber A Q m u t v) D.tables
      (D.literalPost p t j) (side i v) z (transpose pad))
  garbleCost : ∀ (j : IDs Q l), Function.Injective j → ∀ m u t p v z i,
    Fits S (D.fiber A Q m u t v z) (Literals.release D.P j (D.literalPost p t j) z)
      (fun _ => Literals.selected D.tables (side i v))

variable {sim : F → Y → Law (T × Active n k)}

theorem compare_pair (sec : D.Private A S Q α β sim) (hβ : 0 ≤ β)
    (m : M) (t : Str b) (p : Siblings b k) (u : U) (j : IDs Q l)
    (hj : Function.Injective j) (v : Pairing n) :
    let obs := D.fiber A Q m u t v
    let game := Literals.actual D.P j obs D.tables (D.literalPost p t j)
    |game v.1 - game v.2| ≤ 2*(n*α + Q*β) := by
  intro obs game
  let pretend := Literals.ideal D.P j obs (D.literalPost p t j) sim
  have cmp (i : Bool) : |game (side i v) - pretend (fun f => D.eval f (side i v))| ≤ n*α + Q*β :=
    Literals.privacy D.P j obs D.tables (D.literalPost p t j) (side i v) D.eval sim (sec.hidden j hj)
      (sec.garble _) hβ (fun z => sec.maskCost j hj m u t p v z i)
      (fun z => sec.garbleCost j hj m u t p v z i)
  have same : pretend (fun f => D.eval f v.1) = pretend (fun f => D.eval f v.2) := by
    apply Law.ex_congr
    intro z
    apply Dialogue.agree
    intro h f hf
    exact congrArg (fun y => (sim f y).bind (Literals.release D.P j (D.literalPost p t j) z h f)) hf
  rw [two_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add (cmp false) ?_)
  rw [abs_sub_comm]
  change |game v.2 - pretend (fun f => D.eval f v.1)| ≤ _
  rw [same]
  exact cmp true

theorem compare_all (sec : D.Private A S Q α β sim) (hβ : 0 ≤ β)
    (m : M) (t : Str b) (p : Siblings b k) (u : U) (j : IDs Q l)
    (hj : Function.Injective j) :
    |(unif (Bundle n k)).ex (D.doneAt A false m t p u j) -
     (unif (Bundle n k)).ex (D.doneAt A true m t p u j)| ≤ 2^(2*n+1)*(n*α+Q*β) := by
  rw [by_pair,by_pair,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun v _ => D.compare_pair A sec hβ m t p u j hj v)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp only [Fintype.card_prod, Str, F2, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_succ,two_mul n,pow_add]
  exact le_of_eq (by ring)

omit [Bits T] in
theorem average {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ m t p u (j : IDs Q l), Function.Injective j →
      |(unif (Bundle n k)).ex (D.doneAt A false m t p u j) -
       (unif (Bundle n k)).ex (D.doneAt A true m t p u j)| ≤ c) :
    |D.isolated A false Q - D.isolated A true Q| ≤ c + (Q.choose 2:ℝ)/2^l := by
  apply Law.abs_ex_sub_le_const
  intro m
  apply Law.abs_ex_sub_le_const
  intro t
  refine ((unif (IDs Q l)).abs_ex_sub_le (e := fun j =>
    |D.finish A false m t j - D.finish A true m t j|) (fun _ => le_rfl)).trans ?_
  apply le_trans _ (add_le_add le_rfl (collisions Q l))
  apply Law.ex_le_add_pr _ (by positivity)
  · intro j
    have h (i : Bool) : D.finish A i m t j ∈ Set.Icc (0:ℝ) 1 :=
      ⟨Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ =>
        Law.ex_nonneg _ _ fun _ => (Dialogue.range _ _).1,
        Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ =>
        Law.ex_le_const _ fun _ => (Dialogue.range _ _).2⟩
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (h true).1).trans (h false).2,
      (sub_le_self _ (h false).1).trans (h true).2⟩
  · intro j hj
    apply Law.abs_ex_sub_le_const
    intro r
    apply Law.abs_ex_sub_le_const
    intro u
    exact h m t (cut D.G r t) u j (not_not.mp hj)

theorem compare_isolated (sec : D.Private A S Q α β sim) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    |D.isolated A false Q - D.isolated A true Q| ≤
      2^(2*n+1)*(n*α+Q*β) + (Q.choose 2:ℝ)/2^l := by
  exact D.average A (by positivity) (D.compare_all A sec hβ)

variable [Bits U] [Bits V] [Bits W] [Bits M]

/-- Proposition 4.4 for the real, stateless algorithms, with all
primitive and cost hypotheses visible. -/
theorem finite_adaptive (sec : D.Security S η ε γ δ) (cost : ∀ i, D.Costs A i Q S)
    (priv : D.Private A S Q α β sim) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    |accept D.eval A false D.scheme.real - accept D.eval A true D.scheme.real| ≤
      2*loss a b Q η ε γ δ + 2^(2*n+1)*(n*α + Q*β) + (Q.choose 2:ℝ)/2^l := by
  have e := D.isolate A false sec (cost false) hε hδ
  have g := D.isolate A true sec (cost true) hε hδ
  rw [abs_sub_comm] at g
  have f := D.compare_isolated A priv hα hβ
  refine (abs_sub_le _ _ _).trans ((add_le_add e ((abs_sub_le _ _ _).trans (add_le_add f g))).trans ?_)
  exact le_of_eq (by ring)
end CompactFE.Programs
