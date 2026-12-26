module
public import FE.Programs
@[expose] public section


/-! Lemma 4.2 up to the final birthday bound. All requests are answered
adaptively. In the shared-root comparison the common seed is replaced
just once, including all its occurrences in later functional keys. -/
noncomputable section
namespace CompactFE.Programs
open Cryptography Complexity Dialogue
open scoped Classical
variable {n a b k l Q S : ℕ} {F Y M W T U V : Type} {η ε γ δ : ℝ}
variable (D : Programs n a b k l F Y M W T U V)
variable (A : Observer M U n b k l F V) (i : Bool)
abbrev IDs (Q l : ℕ) := Fin Q → Str l

def before (m : M) (r : Str k) (t : Str b) (j : IDs Q l) (u : U) : ℝ :=
  (D.watch A i Q m u t (leaf D.G D.R r t)).score (fun h => D.ordinary r (j h))

def direct (Q : ℕ) (z : M × Str b) : ℝ :=
  (unif (Str k)).ex fun r => (D.fullPublic z.1 r).ex fun u =>
    (unif (IDs Q l)).ex fun j => D.before A i z.1 r z.2 j u

def tags : Law (M × Str b) := D.maps.bind fun m => law fun σ => (m,D.tag m σ)

def rootTest (m : M) (t : Str b) (j : IDs Q l) (z : Siblings b k × Bundle n k) : ℝ :=
  (D.puncturePublic m z.1).ex fun u =>
    (D.watch A i Q m u t z.2).score fun h f =>
      (D.replaced z.1 z.2 t (j h) f).bind (emit (j h) f)

variable [Finite W] [Nonempty W]
def doneAt (m : M) (t : Str b) (p : Siblings b k) (u : U) (j : IDs Q l) (w : Bundle n k) : ℝ :=
  (D.watch A i Q m u t w).score (fun h => D.fresh p t w (j h))

def isolated (Q : ℕ) : ℝ :=
  D.maps.ex fun m => (unif (Str b)).ex fun t => (unif (IDs Q l)).ex fun j =>
    (unif (Str k)).ex fun r => (D.puncturePublic m (cut D.G r t)).ex fun u =>
      (unif (Bundle n k)).ex fun w => D.doneAt A i m t (cut D.G r t) u j w

omit [Finite W] [Nonempty W] in
theorem direct_bound (q : ℕ) (within : ∀ pk, Within (A pk) q)
    (correct : ∀ m r, (D.fullPublic m r).pr (fun u => ¬D.scheme.SendGood m r u) ≤ η) :
    |accept D.eval A i D.scheme.real - D.tags.ex (D.direct A i q)| ≤ η := by
  let old := fun m r u => (run D.eval (D.scheme.keygen r) (fun x => law (D.scheme.enc (m,u) x))
    i (A (m,u)) (fun _ => True) none).pr (fun z => z ≠ none)
  let new := fun m r u => (unif (Str a)).ex fun σ =>
    (unif (IDs q l)).ex fun j => D.before A i m r (D.tag m σ) j u
  have eq (m r u) (h : D.scheme.SendGood m r u) : old m r u = new m r u := by
    refine (presampled D.eval i (A (m,u)) (D.scheme.keygen r) (unif (Str a))
      (fun σ x => D.scheme.enc (m,u) x σ) (within _)).trans ?_
    apply Law.ex_congr
    intro σ
    have e : (fun x => D.scheme.enc (m,u) x σ) =
        (fun x => (D.tag m σ,chooseRows (outer (leaf D.G D.R r (D.tag m σ))) x)) := by
      funext x
      exact Prod.ext rfl (congrArg (fun z => chooseRows z x) (h σ))
    rw [e]
    exact (presample (D.watch A i q m u (D.tag m σ) (leaf D.G D.R r (D.tag m σ)))
      (fun _ f j => D.ordinary r j f)).symm
  change |(D.maps.ex fun m => (unif (Str k)).ex fun r =>
    (D.fullPublic m r).ex (old m r)) - (D.maps.ex fun m =>
      (unif (Str a)).ex fun σ => D.direct A i q (m,D.tag m σ))| ≤ η
  apply Law.abs_ex_sub_le_const
  intro m
  unfold direct
  rw [Law.ex_comm (unif (Str a))]
  apply Law.abs_ex_sub_le_const
  intro r
  dsimp -failIfUnchanged only
  rw [Law.ex_comm (unif (Str a))]
  refine ((D.fullPublic m r).abs_ex_sub_le (e := fun u =>
    if ¬D.scheme.SendGood m r u then 1 else 0) ?_).trans ?_
  · intro u
    change |old m r u - new m r u| ≤ if ¬D.scheme.SendGood m r u then 1 else 0
    by_cases h : ¬ D.scheme.SendGood m r u
    · rw [if_pos h]
      have h₀ : 0 ≤ old m r u := Law.pr_nonneg _ _
      have h₁ : old m r u ≤ 1 := Law.pr_le_one _ _
      have h₂ : 0 ≤ new m r u := Law.ex_nonneg _ _ fun _ =>
        Law.ex_nonneg _ _ fun _ => (Dialogue.range _ _).1
      have h₃ : new m r u ≤ 1 := Law.ex_le_const _ fun _ =>
        Law.ex_le_const _ fun _ => (Dialogue.range _ _).2
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    · rw [if_neg h,eq m r u (not_not.mp h),sub_self,abs_zero]
  · simpa only [Law.pr_eq] using correct m r

variable [Bits U] [Bits V] [Bits W] [Bits M]

structure Security (S : ℕ) (η ε γ δ : ℝ) : Prop where
  correct : ∀ m r, (D.fullPublic m r).pr (fun u => ¬D.scheme.SendGood m r u) ≤ η
  generator : Indist S γ D.tags (D.maps.prod (unif (Str b)))
  send : ∀ m r t, D.scheme.send m r = cutSend D.G D.R (D.tag m) (cut D.G r t) →
    Indist S ε (D.fullPublic m r) (D.puncturePublic m (cut D.G r t))
  read : ∀ f j r s t, D.scheme.read f j r s =
      cutRead D.G D.R D.P D.inner f j (cut D.G r t) (cut D.G s t) (D.scheme.read f j r s t) →
    Indist S ε (D.secret f j r s)
      (D.punctureSecret f j (cut D.G r t) (cut D.G s t) (D.scheme.read f j r s t))
  outer : ∀ t : Str b, Omitted D.G D.R t S δ
  inner : ∀ (t : Str b) f, Omitted D.G (D.E f) t S δ

structure Costs (Q S : ℕ) : Prop where
  within : ∀ pk, Within (A pk) Q
  tag : Testable S (D.direct A i Q)
  send : ∀ m r t (j : IDs Q l), Testable S (D.before A i m r t j)
  read : ∀ m r t (j : IDs Q l) u,
    Fits S (D.watch A i Q m u t (leaf D.G D.R r t)) (fun h => emit (j h))
      (fun h => D.originals r (j h))
  shared : ∀ m t (j : IDs Q l), Testable S (D.rootTest A i m t j)
  tape : ∀ m t (j : IDs Q l) u p w,
    Fits S (D.watch A i Q m u t w) (fun h => D.after p w (j h)) (fun _ => D.missing t)

end CompactFE.Programs
