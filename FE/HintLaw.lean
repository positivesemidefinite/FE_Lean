module
public import FE.HintAffine
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The exact distribution of the hint instances. Resample all unused
labels after fixing the hidden input and translated description. -/
noncomputable section
namespace CompactFE.Hint
open Cryptography Complexity ThreeXors.Paper Binary
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {q d p n r : ℕ} [NeZero q] [NeZero n] (e : Fin p ↪ Fin n)

def refresh (v : Str n) (y z : Random n) : Random n :=
  fun a => if a.2 = v a.1.1 then z a else y a

theorem refresh_law (v : Str n) :
    ((unif (Random n)).bind fun z => law fun y => refresh v y z) = unif _ := by
  unfold law
  simp only [Law.map]
  rw [Law.bind_comm]
  rw [unif_fun]
  exact Law.pi_resample (fun _ => unif F2) (fun a : Pos n × F2 => a.2 = v a.1.1)

theorem legal_mix (v : Str n) (g : Random n → Code n)
    (dependsOn : ∀ y z, g (refresh v z y) = g y)
    (correct : ∀ y i j, (g y).run v (finProdFinEquiv (i,j)) = active v y (i,j)) :
    (law fun y : Random n => (g y,arrange y)) =
    ((unif (Random n)).bind fun y => law (hintInstance (g y) v)) := by
  unfold law
  conv_lhs => rw [← refresh_law v,Law.bind_map]
  apply Law.bind_congr
  intro y
  rw [law,Law.map_map,← law_bijective (arrange (n := n)).bijective,law,Law.map_map]
  apply Law.map_congr
  intro z
  rw [dependsOn]
  refine Prod.ext rfl ?_
  funext i b j
  change (if b = v i then y ((i,j),b) else z ((i,j),b)) =
    if b = v i then (g y).run v (finProdFinEquiv (i,j)) else z ((i,j),b)
  rw [correct]
  by_cases h : b = v i <;> simp [h,active]

def test (c : Data q p n → Code n) (R : Law (Data q p n)) (θ : F2) : Law (View n) :=
  (unif (Random n)).bind fun y => R.map fun w => (c (w + move e q θ y),arrange y)

def ideal (c : Data q p n → Code n) : Law (View n) :=
  (unif (Random n)).bind fun y => law fun w : Data q p n => (c w,arrange y)

theorem uniform_test (c : Data q p n → Code n) (θ : F2) :
    test e c (unif _) θ = ideal c := by
  apply Law.bind_congr
  intro y
  exact law_comp (law_add_right (move e q θ y)) (fun w => (c w,arrange y))

theorem real_test (i : ℕ) (hi : 1 ≤ i)
    {f : Str (coins (4^i)) → Vec (modulus (4^i)) (p+1)} (hf : bounded (4^i) f)
    (c : Data (modulus (4^i)) p n → Code n)
    (runs : ∀ z x i j, (c z).run x (finProdFinEquiv (i,j)) = read (project e x) (z (i,j)))
    (θ : F2) :
    test e c (batch (Pos n) (law f)) θ =
      ((unif (Side (modulus (4^i)) p (coins (4^i)) (Pos n))).bind fun ω =>
        (unif (Random n)).bind fun y =>
          let v := x e θ ω.1
          law (hintInstance (c (clean f ω v y)) v)) := by
  let Ω := Side (modulus (4^i)) p (coins (4^i)) (Pos n)
  let g := fun (ω : Ω) y => c (clean f ω (x e θ ω.1) y)
  have he (y : Random n) :
      ((batch (Pos n) (law f)).map fun w => (c (w + move e _ θ y),arrange y)) =
        law fun ω : Ω => (g ω y,arrange y) := by
    rw [← batch_law,law,Law.map_map]
    simp only [affine e]
    exact law_comp (law_add_right (change e (modulus (4^i)) (coins (4^i)) θ y))
      (fun ω : Ω => (g ω y,arrange y))
  simp only [test,he]
  change ((unif (Random n)).bind fun y => (unif Ω).bind fun ω => Law.pure (g ω y,arrange y)) = _
  rw [Law.bind_comm]
  apply Law.bind_congr
  intro ω
  apply legal_mix (x e θ ω.1) (g ω)
  · intro y z
    have same : active (x e θ ω.1) (refresh (x e θ ω.1) z y) = active (x e θ ω.1) y := by
      funext a
      simp [active,refresh]
    simp only [g,clean,same]
  · intro y a j
    simp only [g,runs,tail,clean_read i hi hf]

end CompactFE.Hint
