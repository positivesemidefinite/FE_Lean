module
public import FE.FallbackCost
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Polynomial cost of seed evaluation. As with the public length,
the bound is uniform over all shorter security parameters. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Shared Complexity Cryptography Filter ThreeXors.Paper Topology Core
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 4200000
variable {κ c₀ a₀ z u w p x : ℕ} {sel : Bool} {ρ : ℝ} {I Y : Type} {run : I → Str p → Y}

def evalCap (s : Setting κ c₀) (a₀ r t u l j : ℕ) :=
  let d := dim u (j+2)
  let A := a u (l,0)
  let W := sendBound (shortDim u (l,0)) d
  let V := 2^t+W
  expandedWork κ c₀ a₀ u r W A + directWork s a₀ r A (longSeed d) V

theorem poly_evalCap (s : Setting κ c₀) (a₀ r t : ℕ)
    (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) {l : ℕ → ℕ} (h : PolyBounded l) :
    PolyBounded (fun j => evalCap s a₀ r t u (l j) j) := by
  let q (j : ℕ) := shortDim u (l j,0)
  let d (j : ℕ) := dim u (j+2)
  let A (j : ℕ) := a u (l j,0)
  have pd : PolyBounded d := dim_poly (u := u) (d := fun i => i+2)
    (by fun_prop) (by intro i; change 1 ≤ i+2; omega)
  have pq : PolyBounded q := (show PolyBounded fun i => shortDim u (i,0)
    from PolyBounded.id.of_eventually_le (short_small u)).comp h
  have pA : PolyBounded A := seed_poly pq (fun _ => ⟨_,le_max_left _ _,rfl⟩)
  have pm := sample_poly pq
  have pe : PolyBounded (fun j => ell (q j)) := by unfold ell; fun_prop
  have pg := Interval.raw_poly pd (fun _ => ⟨_,le_max_left _ _,rfl⟩)
  have pt := Interval.raw_poly pq (fun _ => ⟨_,le_max_left _ _,rfl⟩)
  have pl : PolyBounded (fun i => longSeed (d i)) :=
    long_poly (u := u) (sel := true) (f := fun _ => 0) (by fun_prop)
  have pw : PolyBounded (fun i => sendBound (q i) (d i)) := by
    have seed : PolyBounded (fun i => shortSeed (q i)) := pA
    unfold sendBound senderPrice branchPrice siblingsWork walk
    dsimp -failIfUnchanged only
    fun_prop
  have pD := dim_poly (u := u) (d := fun i => 2*A i) (by fun_prop)
    (by intro i; have P : 0 < A i := (shortDraw u (l i,0)).bits; beta_reduce; omega)
  have pL : PolyBounded (fun i => longSeed (dim u (2*A i))) := by
    have hs := seed_poly pD (fun _ => ⟨_,le_max_left _ _,rfl⟩)
    have hm := sample_poly pD
    unfold longSeed
    exact ((hm.mul pD).mul (show PolyBounded (fun i => ell (dim u (2*A i))) by unfold ell; fun_prop)).add hs
  have extra := Interval.raw_poly pD (fun _ => ⟨_,le_max_left _ _,rfl⟩)
  have prices := (price_poly u).comp ((PolyBounded.const 2).mul pA)
  have small := (length_poly κ c₀ a₀ hr hr' hu).comp h
  have item : PolyBounded (fun j => itemLength κ c₀ a₀ (20*(2*A j))) := small
  have job : PolyBounded (fun j => jobWork κ c₀ a₀ u (2*A j)) := by
    unfold jobWork
    fun_prop
  have exp : PolyBounded (fun j => expandedWork κ c₀ a₀ u r (sendBound (q j) (d j)) (A j)) := by
    unfold expandedWork wiresAt GC.readPrice
    dsimp -failIfUnchanged only
    fun_prop
  have dir : PolyBounded (fun j => directWork s a₀ r (A j) (longSeed (d j)) (2^t+sendBound (q j) (d j))) := by
    unfold directWork reserveLength
    dsimp -failIfUnchanged only
    fun_prop
  exact exp.add dir

theorem evaluation_cap (s : Setting κ c₀) (a₀ r t : ℕ)
    (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) :
    ∃ c : ℕ, ∀ j l : ℕ, l ≤ j → evalCap s a₀ r t u l j ≤ (j+2)^c := by
  have H (j : ℕ) : ∃ l ≤ j, ∀ i ≤ j, evalCap s a₀ r t u i j ≤ evalCap s a₀ r t u l j := by
    obtain ⟨l,hl,e⟩ := Finset.exists_max_image (Finset.range (j+1)) (fun l => evalCap s a₀ r t u l j)
      ⟨0,by simp⟩
    exact ⟨l,by simpa using hl,fun i hi => e i (by simpa using hi)⟩
  choose l hl he using H
  obtain ⟨c,hc⟩ := polyBounded_iff_le_pow.mp (poly_evalCap s a₀ r t hr hr' hu (PolyBounded.id.mono hl))
  exact ⟨c,fun j i hi => (he j i hi).trans (hc j)⟩
end CompactFE.Dynamic.Construction
