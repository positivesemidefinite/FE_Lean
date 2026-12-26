module
public import FE.Widths
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The maximum over short parameters is polynomial in the public
size parameter. This covers all indices, even very long messages. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Shared Complexity Cryptography Filter ThreeXors.Paper Topology Core
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 4200000
variable {κ c₀ a₀ z u w p x : ℕ} {sel : Bool} {ρ : ℝ} {I Y : Type} {run : I → Str p → Y}

def pubCap (s : Setting κ c₀) (a₀ t u l j : ℕ) :=
  let d := dim u (j+2)
  let A := a u (l,0)
  let W := sendBound (shortDim u (l,0)) d
  let V := 2^t+W
  wiresAt W (longSeed (dim u (2*A))) * (2*smallLength κ c₀ a₀ u l) +
    reserveLength s a₀ A (longSeed d) V

theorem poly_pubCap (s : Setting κ c₀) (a₀ t : ℕ)
    (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) {l : ℕ → ℕ} (h : PolyBounded l) :
    PolyBounded (fun j => pubCap s a₀ t u (l j) j) := by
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
  have small := (length_poly κ c₀ a₀ hr hr' hu).comp h
  unfold q at pw; unfold d at pw pl
  unfold A at pA pL
  unfold pubCap wiresAt reserveLength
  dsimp -failIfUnchanged only
  fun_prop

theorem polynomial_cap (s : Setting κ c₀) (a₀ t : ℕ)
    (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) :
    ∃ c : ℕ, ∀ j l : ℕ, l ≤ j → pubCap s a₀ t u l j ≤ (j+2)^c := by
  have H (j : ℕ) : ∃ l ≤ j, ∀ i ≤ j, pubCap s a₀ t u i j ≤ pubCap s a₀ t u l j := by
    obtain ⟨l,hl,e⟩ := Finset.exists_max_image (Finset.range (j+1)) (fun l => pubCap s a₀ t u l j)
      ⟨0,by simp⟩
    exact ⟨l,by simpa using hl,fun i hi => e i (by simpa using hi)⟩
  choose l hl he using H
  obtain ⟨c,hc⟩ := polyBounded_iff_le_pow.mp (poly_pubCap s a₀ t hr hr' hu (PolyBounded.id.mono hl))
  exact ⟨c,fun j i hi => (he j i hi).trans (hc j)⟩
end CompactFE.Dynamic.Construction
