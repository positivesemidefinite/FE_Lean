module
public import FE.Isolation
@[expose] public section


noncomputable section
namespace CompactFE.Programs
open Cryptography Complexity Dialogue
open scoped Classical
variable {n a b k l Q S : ℕ} {F Y M W T U V : Type} {η ε γ δ : ℝ}
variable (D : Programs n a b k l F Y M W T U V)
variable (A : Observer M U n b k l F V) (i : Bool)
variable [Finite W] [Nonempty W] [Bits U] [Bits V] [Bits W] [Bits M]

def start (m : M) (t : Str b) (j : IDs Q l) :=
  (unif (Str k)).ex fun r => (D.fullPublic m r).ex (D.before A i m r t j)
def finish (m : M) (t : Str b) (j : IDs Q l) :=
  (unif (Str k)).ex fun r => (D.puncturePublic m (cut D.G r t)).ex fun u =>
    (unif (Bundle n k)).ex (D.doneAt A i m t (cut D.G r t) u j)

omit [Finite W] [Nonempty W] [Bits U] [Bits V] [Bits W] [Bits M] in
theorem direct_eq (m : M) (t : Str b) :
    D.direct A i Q (m,t) = (unif (IDs Q l)).ex (D.start A i m t) := by
  unfold direct start
  dsimp -failIfUnchanged only
  rw [Law.ex_comm (unif (IDs Q l))]
  apply Law.ex_congr
  intro r
  exact Law.ex_comm _ _ _

theorem programs (sec : D.Security S η ε γ δ) (cost : D.Costs A i Q S)
    (e0 : 0 ≤ ε) (m : M) (t : Str b) (j : IDs Q l) (free : t ∉ Set.range (D.tag m)) :
    |D.start A i m t j - (law fun r => (cut D.G r t, leaf D.G D.R r t)).ex
      (D.rootTest A i m t j)| ≤ ε + Q*ε := by
  apply Law.abs_ex_sub_le_const (unif (Str k))
  intro r
  refine (abs_sub_le _ _ _).trans (add_le_add
    ((cost.send m r t j).bound (sec.send m r t (D.sender m r t free))) ?_)
  apply Law.abs_ex_sub_le_const
  intro u
  refine exchange (D.watch A i Q m u t (leaf D.G D.R r t)) (fun h => emit (j h))
    (fun h => D.originals r (j h)) (fun h => D.replaced (cut D.G r t)
      (leaf D.G D.R r t) t (j h)) e0 (cost.read m r t j u) ?_
  intro h f
  exact Indist.bind (unif (Str k)) fun s =>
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
      ((law fun s => cut D.G s t).prod (unif W)).bind (D.after (cut D.G r t) w z f) :=
    funext (D.fresh_eq _ _ _ z)
  simp only [doneAt, he]
  exact exchange (D.watch A i Q m u t w) (fun h => D.after (cut D.G r t) w (j h))
    (fun _ => D.missing t) (fun _ _ => (law fun s => cut D.G s t).prod (unif W))
    d0 (cost.tape m t j u _ _) (fun _ f => sec.inner t f)

omit [Bits U] [Bits V] [Bits W] [Bits M] in
theorem unit_gap (m : M) (t : Str b) (j : IDs Q l) :
    |D.start A i m t j - D.finish A i m t j| ≤ 1 := by
  have ha : D.start A i m t j ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => (Dialogue.range _ _).1,
      Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => (Dialogue.range _ _).2⟩
  have hb : D.finish A i m t j ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ =>
      Law.ex_nonneg _ _ fun _ => (Dialogue.range _ _).1,
      Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ =>
      Law.ex_le_const _ fun _ => (Dialogue.range _ _).2⟩
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hb.1).trans ha.2, (sub_le_self _ ha.1).trans hb.2⟩

def loss (a b Q : ℕ) (η ε γ δ : ℝ) : ℝ :=
  η + γ + (2:ℝ)^a / 2^b + (Q+1:ℝ)*(ε+δ)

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
      rw [direct_eq]
      exact Law.abs_ex_sub_le_const _ (D.unit_gap A i m t)
    · intro t ht
      rw [direct_eq]
      apply Law.abs_ex_sub_le_const
      intro j
      exact (abs_sub_le _ _ _).trans
        (add_le_add (D.programs A i sec cost e0 m t j ht) (D.roots A i sec cost d0 m t j))
  refine (abs_sub_le _ _ _).trans ((add_le_add e ((abs_sub_le _ _ _).trans (add_le_add eg mid))).trans ?_)
  unfold loss
  exact le_of_eq (by ring)
end CompactFE.Programs
