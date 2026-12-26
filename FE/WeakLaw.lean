module
public import FE.WeakCode
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Mask the binary secret by a fresh common key. All the exposed
coordinates depend on at most one bit of the fresh key. -/
noncomputable section
namespace CompactFE.Weak
open Cryptography Complexity ThreeXors.Paper Binary
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {q p b W D t S : ℕ} [NeZero q] {ε : ℝ} {Ω : Type} [Finite Ω] [Nonempty Ω]

def encode (z : Str p) (Y : Fin t → Record q p) (j : Fin t) := (pack q p).write (z,Y j)
theorem once (k : Str p) (Y : Fin t → Record q p) (j : Fin t) (u : Fin (length q p)) :
    ∃ s : Set (Fin p), s.Subsingleton ∧ DependsOn (fun r : Str p => encode (k+r) Y j u) s := by
  rcases (pack q p).writeWire ⟨u,()⟩ with ⟨i,h⟩ | ⟨a,h⟩
  · rcases i with i|i
    · refine ⟨{i.1},Set.subsingleton_singleton,?_⟩
      intro r r' same
      apply Eq.trans (congrFun h (k+r,Y j)).symm
      apply Eq.trans _ (congrFun h (k+r',Y j))
      exact congrArg (k i.1 + ·) (same i.1 rfl)
    · exact ⟨∅,Set.subsingleton_empty,fun r r' _ =>
        (congrFun h (k+r,Y j)).symm.trans (congrFun h (k+r',Y j))⟩
  · exact ⟨∅,Set.subsingleton_empty,fun r r' _ =>
      (congrFun h (k+r,Y j)).symm.trans (congrFun h (k+r',Y j))⟩

theorem public_points (G : Ω → Fin t → Record q p) (U : Ω → Str t)
    (h : PseudorandomGiven (law fun w => (G w,U w)) S ε) :
    PseudorandomGiven (law fun w : Ω × Str p => (encode w.2 (G w.1),U w.1)) S ε := by
  unfold PseudorandomGiven
  rw [law_prod']
  let T := law fun w => (G w,U w)
  let F := fun (r : Str p) (z : (Fin t → Record q p) × Str t) => (encode r z.1,z.2)
  have he : Indist S ε ((unif (Str p)).bind fun r => T.map (F r))
      ((unif (Str p)).bind fun r => ((T.map Prod.fst).prod (unif (Str t))).map (F r)) :=
    Indist.bind _ fun r => Indist.map_proj h (f := F r) (by
      unfold F encode
      exact (IsProj.pi fun j => (pack q p).writeWire.comp
        ((IsProj.const r).prodMk ((IsProj.apply j).comp IsProj.id.fst))).prodMk IsProj.id.snd)
  exact he

theorem weak (k : Ω → Str p) (G : Ω → Fin t → Record q p) (U : Ω → Str t)
    (correct : ∀ w j, Modular.D (∑ i, Modular.residue (G w j i (k w i))) = U w j)
    (h : PseudorandomGiven (law fun w => (G w,U w)) S ε) :
    IsGeneralizedWeakPRF (evaluate q p) t S ε := by
  refine ⟨Ω,inferInstance,inferInstance,fun w r => encode (k w+r) (G w),fun w j u => once _ _ j u,?_⟩
  have eq (w : Ω) (r : Str p) :
      (fun i => evaluate q p (r,encode (k w+r) (G w) i)) = U w := by
    funext j
    rw [encode,eval_packed,correct]
  have claim : (law fun w : Ω × Str p => (encode (k w.1+w.2) (G w.1),
      fun i => evaluate q p (w.2,encode (k w.1+w.2) (G w.1) i))) =
      law fun w : Ω × Str p => (encode w.2 (G w.1),U w.1) := by
    apply law_prod_congr
    intro w
    simp only [eq]
    exact law_comp (law_add_left (k w)) (fun v => (encode v (G w),U w))
  rw [claim]
  exact public_points G U h
end CompactFE.Weak
