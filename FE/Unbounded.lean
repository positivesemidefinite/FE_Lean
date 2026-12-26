module
public import FE.LocalTests
@[expose] public section


/-! No finite bound on the space of requests or key sizes. Each local
test checks the wires of the current circuit, with its past fixed.
Only the scheduling of the reductions depends on the observer. -/
noncomputable section
namespace CompactFE
open Cryptography Complexity Dialogue Programs Local
open scoped Classical
variable {n a b k l Q S : ℕ} {F Y M W T U V : Type} {η ε γ δ α β : ℝ}

structure Variable (n a b k l : ℕ) (F Y M W T U V : Type)
    extends Programs n a b k l F Y M W T U V where
  random : F → Law W
  readTests : Tests F V
  tapeTests : Tests F (Siblings b k × W)
  tableTests : Tests F (T × Active n k)

namespace Variable
variable (D : Variable n a b k l F Y M W T U V)
variable (A : Observer M U n b k l F V) (i : Bool)
def tables (f : F) := (D.random f).map (D.garble f)
def fresh (p : Siblings b k) (t : Str b) (w : Bundle n k) (j : Str l) (f : F) :=
  (D.tables f).bind fun g => D.post p t j f (D.scheme.literal j w g)

theorem fresh_eq (p : Siblings b k) (t : Str b) (w : Bundle n k) (j : Str l) (f : F) :
    D.fresh p t w j f =
      ((law fun s => cut D.G s t).prod (D.random f)).bind (D.after p w j f) :=
  Law.bind_comm (D.random f) (unif (Str k)) (fun ω s =>
    D.answer p j f (cut D.G s t) (D.scheme.literal j w (D.garble f ω)))

def doneAt (m : M) (t : Str b) (p : Siblings b k) (u : U) (j : IDs Q l) (w : Bundle n k) : ℝ :=
  (D.watch A i Q m u t w).score (fun h => D.fresh p t w (j h))

def isolated (Q : ℕ) : ℝ :=
  D.maps.ex fun m => (unif (Str b)).ex fun t => (unif (IDs Q l)).ex fun j =>
    (unif (Str k)).ex fun r => (D.puncturePublic m (cut D.G r t)).ex fun u =>
      (unif (Bundle n k)).ex fun w => D.doneAt A i m t (cut D.G r t) u j w

variable [Bits U] [Bits M]
structure Security (S : ℕ) (η ε γ δ : ℝ) : Prop where
  correct : ∀ m r, (D.fullPublic m r).pr (fun u => ¬D.scheme.SendGood m r u) ≤ η
  generator : Indist S γ D.tags (D.maps.prod (unif (Str b)))
  send : ∀ m r t, t ∉ Set.range (D.tag m) →
    Indist S ε (D.fullPublic m r) (D.puncturePublic m (cut D.G r t))
  read : ∀ f j r s t, D.scheme.read f j r s =
      cutRead D.G D.R D.P D.inner f j (cut D.G r t) (cut D.G s t) (D.scheme.read f j r s t) →
    On D.readTests ε f (D.secret f j r s)
      (D.punctureSecret f j (cut D.G r t) (cut D.G s t) (D.scheme.read f j r s t))
  outer : ∀ t : Str b, Omitted D.G D.R t S δ
  inner : ∀ (t : Str b) f, On D.tapeTests δ f (D.missing t f)
    ((law fun s => cut D.G s t).prod (D.random f))

structure Costs (Q S : ℕ) : Prop where
  within : ∀ pk, Within (A pk) Q
  tag : Testable S (D.direct A i Q)
  send : ∀ m r t (j : IDs Q l), Testable S (D.before A i m r t j)
  read : ∀ m r t (j : IDs Q l) u,
    FitsAt D.readTests (D.watch A i Q m u t (leaf D.G D.R r t)) (fun h => emit (j h))
      (fun h => D.originals r (j h))
  shared : ∀ m t (j : IDs Q l), Testable S (D.rootTest A i m t j)
  tape : ∀ m t (j : IDs Q l) u p w,
    FitsAt D.tapeTests (D.watch A i Q m u t w) (fun h => D.after p w (j h)) (fun _ => D.missing t)

def finish (m : M) (t : Str b) (j : IDs Q l) :=
  (unif (Str k)).ex fun r => (D.puncturePublic m (cut D.G r t)).ex fun u =>
    (unif (Bundle n k)).ex (D.doneAt A i m t (cut D.G r t) u j)

theorem programs (sec : D.Security S η ε γ δ) (cost : D.Costs A i Q S)
    (e0 : 0 ≤ ε) (m : M) (t : Str b) (j : IDs Q l) (free : t ∉ Set.range (D.tag m)) :
    |D.toPrograms.start A i m t j - (law fun r => (cut D.G r t, leaf D.G D.R r t)).ex
      (D.rootTest A i m t j)| ≤ ε + Q*ε := by
  apply Law.abs_ex_sub_le_const (unif (Str k))
  intro r
  refine (abs_sub_le _ _ _).trans (add_le_add
    ((cost.send m r t j).bound (sec.send m r t free)) ?_)
  apply Law.abs_ex_sub_le_const
  intro u
  refine exchangeAt (D.watch A i Q m u t (leaf D.G D.R r t)) (fun h => emit (j h))
    (fun h => D.originals r (j h)) (fun h => D.replaced (cut D.G r t)
      (leaf D.G D.R r t) t (j h)) e0 (cost.read m r t j u) ?_
  intro h f
  exact on_bind (unif (Str k)) fun s =>
    sec.read f (j h) r s t (D.reader f (j h) r s t)

theorem roots (sec : D.Security S η ε γ δ) (cost : D.Costs A i Q S)
    (d0 : 0 ≤ δ) (m : M) (t : Str b) (j : IDs Q l) :
    |(law fun r => (cut D.G r t, leaf D.G D.R r t)).ex (D.rootTest A i m t j) -
      D.finish A i m t j| ≤ δ + Q*δ := by
  refine (abs_sub_le _ _ _).trans (add_le_add
    ((cost.shared m t j).bound (sec.outer t)) ?_)
  rw [Law.ex_prod, law, Law.ex_map]
  apply Law.abs_ex_sub_le_const
  intro r
  unfold rootTest
  dsimp -failIfUnchanged only
  rw [Law.ex_comm (unif (Bundle n k))]
  apply Law.abs_ex_sub_le_const
  intro u
  apply Law.abs_ex_sub_le_const
  intro w
  have he (z : Str l) : D.fresh (cut D.G r t) t w z = fun f =>
      ((law fun s => cut D.G s t).prod (D.random f)).bind (D.after (cut D.G r t) w z f) :=
    funext (D.fresh_eq _ _ _ z)
  simp only [doneAt, he]
  exact exchangeAt (D.watch A i Q m u t w) (fun h => D.after (cut D.G r t) w (j h))
    (fun _ => D.missing t) (fun _ f => (law fun s => cut D.G s t).prod (D.random f))
    d0 (cost.tape m t j u _ _) (fun _ f => sec.inner t f)

omit [Bits U] [Bits M] in
theorem unit_gap (m : M) (t : Str b) (j : IDs Q l) :
    |D.toPrograms.start A i m t j - D.finish A i m t j| ≤ 1 := by
  have ha : D.toPrograms.start A i m t j ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => (Dialogue.range _ _).1,
      Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => (Dialogue.range _ _).2⟩
  have hb : D.finish A i m t j ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ =>
      Law.ex_nonneg _ _ fun _ => (Dialogue.range _ _).1,
      Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ =>
      Law.ex_le_const _ fun _ => (Dialogue.range _ _).2⟩
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hb.1).trans ha.2, (sub_le_self _ ha.1).trans hb.2⟩

theorem isolate (sec : D.Security S η ε γ δ) (cost : D.Costs A i Q S)
    (e0 : 0 ≤ ε) (d0 : 0 ≤ δ) :
    |accept D.eval A i D.scheme.real - D.isolated A i Q| ≤ loss a b Q η ε γ δ := by
  have eg := (cost.tag).bound sec.generator
  have e := D.direct_bound A i Q cost.within sec.correct
  have mid : |(D.maps.prod (unif (Str b))).ex (D.direct A i Q) - D.isolated A i Q| ≤
      (ε + Q*ε + (δ + Q*δ)) + (2:ℝ)^a/2^b := by
    rw [Law.ex_prod]
    apply Law.abs_ex_sub_le_const
    intro m
    refine ((unif (Str b)).abs_ex_sub_le (e := fun t =>
      |D.direct A i Q (m,t) - (unif (IDs Q l)).ex (D.finish A i m t)|)
      (fun _ => le_rfl)).trans ?_
    apply le_trans _ (add_le_add le_rfl (image_bound (D.tag m)))
    apply Law.ex_le_add_pr _ (by positivity)
    · intro t
      rw [Programs.direct_eq]
      exact Law.abs_ex_sub_le_const _ (D.unit_gap A i m t)
    · intro t ht
      rw [Programs.direct_eq]
      apply Law.abs_ex_sub_le_const
      intro j
      exact (abs_sub_le _ _ _).trans
        (add_le_add (D.programs A i sec cost e0 m t j ht) (D.roots A i sec cost d0 m t j))
  refine (abs_sub_le _ _ _).trans ((add_le_add e ((abs_sub_le _ _ _).trans (add_le_add eg mid))).trans ?_)
  unfold loss
  exact le_of_eq (by ring)
theorem by_pair (m : M) (t : Str b) (p : Siblings b k) (u : U) (j : IDs Q l) (i : Bool) :
    (unif (Bundle n k)).ex (D.doneAt A i m t p u j) =
    ∑ v : Pairing n, Literals.actual D.P j (D.fiber A Q m u t v) D.tables
      (D.literalPost p t j) (side i v) := by
  unfold doneAt watch
  simp only [partition, true_or, and_self, if_true, Option.isSome_none, Law.ex_sum]
  rfl


structure Private (S Q : ℕ) (α β : ℝ) (sim : F → Y → Law (T × Active n k)) : Prop where
  hidden : ∀ j : IDs Q l, Function.Injective j →
    Pseudorandom (law (CompactFE.hidden (n := n) D.P j)) S (n*α)
  garble : ∀ x f, On D.tableTests β f (Literals.selected D.tables x f) (sim f (D.eval f x))
  maskCost : ∀ (j : IDs Q l), Function.Injective j → ∀ m u t p v z i,
    Testable S (fun pad => Literals.rows D.P j (D.fiber A Q m u t v) D.tables
      (D.literalPost p t j) (side i v) z (transpose pad))
  garbleCost : ∀ (j : IDs Q l), Function.Injective j → ∀ m u t p v z i,
    FitsAt D.tableTests (D.fiber A Q m u t v z) (Literals.release D.P j (D.literalPost p t j) z)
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
    privacyAt D.P j obs D.tables (D.literalPost p t j) (side i v) D.eval sim (sec.hidden j hj)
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



/-- Proposition 4.4 for the real, stateless algorithms, with all
primitive and cost hypotheses visible. -/
theorem adaptive (sec : D.Security S η ε γ δ) (cost : ∀ i, D.Costs A i Q S)
    (priv : D.Private A S Q α β sim) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    |accept D.eval A false D.scheme.real - accept D.eval A true D.scheme.real| ≤
      2*loss a b Q η ε γ δ + 2^(2*n+1)*(n*α + Q*β) + (Q.choose 2:ℝ)/2^l := by
  have e := D.isolate A false sec (cost false) hε hδ
  have g := D.isolate A true sec (cost true) hε hδ
  rw [abs_sub_comm] at g
  have f := D.compare_isolated A priv hα hβ
  refine (abs_sub_le _ _ _).trans ((add_le_add e ((abs_sub_le _ _ _).trans (add_le_add f g))).trans ?_)
  exact le_of_eq (by ring)
theorem single (v : Pairing n) (sel : ∀ pk, Announces v (A pk))
    (m : M) (t : Str b) (p : Siblings b k) (u : U) (j : IDs Q l) (i : Bool) :
    (unif (Bundle n k)).ex (D.doneAt A i m t p u j) =
    Literals.actual D.P j (D.fiber A Q m u t v) D.tables (D.literalPost p t j) (side i v) := by
  rw [by_pair,Finset.sum_eq_single v]
  · intro w _ hw
    unfold Literals.actual fiber
    simp only [fun c R => mismatch D.eval hw c _ (sel (m,u)) (q := Q) R, Law.ex_const]
  · simp


variable {sim : F → Y → Law (T × Active n k)}

theorem selective (v : Pairing n) (sel : ∀ pk, Announces v (A pk))
    (sec : D.Security S η ε γ δ) (cost : ∀ i, D.Costs A i Q S)
    (priv : D.Private A S Q α β sim) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    |accept D.eval A false D.scheme.real - accept D.eval A true D.scheme.real| ≤
      2*loss a b Q η ε γ δ + 2*(n*α + Q*β) + (Q.choose 2:ℝ)/2^l := by
  have e := D.isolate A false sec (cost false) hε hδ
  have g := D.isolate A true sec (cost true) hε hδ
  rw [abs_sub_comm] at g
  have f : |D.isolated A false Q - D.isolated A true Q| ≤
      2*(n*α + Q*β) + (Q.choose 2:ℝ)/2^l := by
    apply D.average A (by positivity)
    intro m t p u j hj
    rw [single _ _ v sel,single _ _ v sel]
    exact D.compare_pair A priv hβ m t p u j hj v
  refine (abs_sub_le _ _ _).trans ((add_le_add e ((abs_sub_le _ _ _).trans (add_le_add f g))).trans ?_)
  exact le_of_eq (by ring)

end Variable
end CompactFE
