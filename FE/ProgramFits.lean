module
public import FE.ProgramPrice
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! No degree depending on the observer occurs in the two topologies. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Topology AnyInput Concrete Core Filter Shared
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 4200000
variable {u : ℕ} {sel : Bool} {ρ : ℝ} {n : ℕ → ℕ}

theorem long_dimension (hn : PolyBounded n) : PolyBounded (fun i => longDim u sel (i,n i)) := by
  apply dim_poly (u := u) (d := fun i => if sel then i+2 else i+n i+2)
  · cases sel <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  · intro i; split <;> omega

theorem poly_send (hn : PolyBounded n) :
    PolyBounded (fun i => sendBound (shortDim u (i,n i)) (longDim u sel (i,n i))) := by
  have ht : PolyBounded (fun i => shortDim u (i,n i)) := PolyBounded.id.of_eventually_le (short_small u)
  have he : PolyBounded (fun i => ell (shortDim u (i,n i))) := by unfold ell; fun_prop
  have hs := seed_poly ht (fun _ => ⟨_,le_max_left _ _,rfl⟩)
  have hm := sample_poly ht
  have hg := Interval.raw_poly ht (fun _ => ⟨_,le_max_left _ _,rfl⟩)
  have hl := long_poly (u := u) (sel := sel) hn
  have hD := Interval.raw_poly (long_dimension (u := u) (sel := sel) hn)
    (fun _ => ⟨_,le_max_left _ _,rfl⟩)
  unfold sendBound senderPrice branchPrice siblingsWork walk
  dsimp -failIfUnchanged only
  fun_prop

theorem poly_read (hn : PolyBounded n) (c : ℕ) :
    PolyBounded (fun i => readBound (n i) i (b u (i,n i)) (longDim u sel (i,n i))
      ((i+2)^c) ((i+2)^c)) := by
  have ht : PolyBounded (fun i => shortDim u (i,n i)) := PolyBounded.id.of_eventually_le (short_small u)
  have hs := seed_poly ht (fun _ => ⟨_,le_max_left _ _,rfl⟩)
  have hl := long_poly (u := u) (sel := sel) hn
  have hD := Interval.raw_poly (long_dimension (u := u) (sel := sel) hn)
    (fun _ => ⟨_,le_max_left _ _,rfl⟩)
  unfold readBound readerPrice branchPrice masksPrice siblingsWork walk payloadLen GC.price b a
  dsimp -failIfUnchanged only
  fun_prop

theorem below_tag (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ)
    {f : ℕ → ℕ} (hf : PolyBounded f) : ∀ᶠ i in atTop, f i ≤ 2^a u (i,0) := by
  obtain ⟨c,hc⟩ := polyBounded_iff_le_pow.mp hf
  filter_upwards [tag_large hr hr' hu (2*c),eventually_ge_atTop 2] with i h hi
  exact (hc i).trans ((Nat.pow_le_pow_left (by nlinarith : i+2 ≤ i^2) c).trans (by rw [← pow_mul]; exact h))

theorem fits_all (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) (c : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ n ≤ (i+2)^c,
      sendBound (shortDim u (i,n)) (longDim u sel (i,n)) ≤ 2^a u (i,n) ∧
      ∀ f : Query n, querySize f ≤ (i+2)^c →
        readBound n i (b u (i,n)) (longDim u sel (i,n)) f.1 f.2.1 ≤ 2^a u (i,n) := by
  apply diagonal
  intro n hn
  have h : PolyBounded n := (show PolyBounded (fun i => (i+2)^c) by fun_prop).mono hn
  filter_upwards [below_tag hr hr' hu (poly_send (u := u) (sel := sel) h),
    below_tag hr hr' hu (poly_read (u := u) (sel := sel) h c)] with i hi he
  refine ⟨hi,fun f hf => le_trans ?_ he⟩
  unfold querySize at hf
  unfold readBound readerPrice branchPrice masksPrice siblingsWork walk payloadLen GC.price
  dsimp -failIfUnchanged only
  gcongr <;> omega

end CompactFE.Dynamic.Construction
