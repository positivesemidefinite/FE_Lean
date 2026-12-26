module
public import FE.RawCost
public import FE.CircuitCosts
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Discharge the sampler and generator fields of the outer reduction.
A single exponent covers all input lengths, including the selective case. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Shared Complexity Cryptography Filter ThreeXors.Paper
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2600000
variable {κ c₀ a₀ z u : ℕ} {sel : Bool} {ρ : ℝ}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)

structure Samplers : Prop where
  short : ∀ i, (D.short i).sampler = Interval.sampler (sp u i)
  long : ∀ i, (D.long i).sampler = Interval.sampler (lp u sel i)

theorem outer_gates (u : ℕ) (sel : Bool) :
    ∃ c : ℕ, ∀ i : Index,
    Interval.rawGates (shortDim u i) ≤ allowance sel c i ∧
    Interval.rawGates (longDim u sel i) ≤ allowance sel c i := by
  have ht : PolyBounded (fun i => shortDim u (i,0)) := PolyBounded.id.of_eventually_le (short_small u)
  have hl := dim_poly (u := u) (d := fun i => i+2) (by fun_prop) (by intro i; change 1 ≤ i+2; omega)
  obtain ⟨a,ha⟩ := polyBounded_iff_le_pow.mp (Interval.raw_poly ht (fun _ => ⟨_,le_max_left _ _,rfl⟩))
  obtain ⟨b,hb⟩ := polyBounded_iff_le_pow.mp (Interval.raw_poly hl (fun _ => ⟨_,le_max_left _ _,rfl⟩))
  refine ⟨a+b, fun i => ⟨(ha i.1).trans ?_,?_⟩⟩
  · unfold allowance size
    split <;> gcongr <;> omega
  · have eq : longDim u sel i = dim u (size sel i + 2) := by
      unfold longDim size; split <;> rfl
    rw [eq]
    exact (hb _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem public_cost (h : D.Samplers) {d : ℕ}
    (width : ∀ i, (D.family O).width i ≤ allowance sel d i)
    (seed : ∀ i, HasCirc (D.Evaluation O i) (allowance sel d i)) :
    ∃ a : ℕ, D.PublicCost O a := by
  obtain ⟨c,hc⟩ := outer_gates u sel
  have grow (i : Index) : allowance sel d i ≤ allowance sel (c+d) i :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have up (i : Index) : allowance sel c i ≤ allowance sel (c+d) i :=
    Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨c+d,fun i => (width i).trans (grow i),?_,?_,fun i => (seed i).mono (grow i)⟩
  · intro i
    rw [h.short]
    exact (Interval.raw_cost (sp _ _) ⟨_,rfl⟩).mono ((hc i).1.trans (up i))
  · intro i
    rw [h.long]
    exact (Interval.raw_cost (lp _ _ _) ⟨_,rfl⟩).mono ((hc i).2.trans (up i))

theorem concrete_compact (h : D.Samplers) {d : ℕ}
    (width : ∀ i, (D.family O).width i ≤ allowance sel d i)
    (seed : ∀ i, HasCirc (D.Evaluation O i) (allowance sel d i)) :
    ∃ c, ∀ p : Index,
      (samples (shortDim u p) * shortDim u p * ell (shortDim u p) +
        (D.family O).width p ≤ publicLimit sel c p) ∧
      b u p + p.2 * (1+k u sel p) ≤ publicLimit sel c p ∧
      HasCirc ((D.family O).encrypt p) (publicLimit sel c p) := by
  obtain ⟨_,h⟩ := D.public_cost O h width seed
  exact D.compact O h

end CompactFE.Dynamic.Construction
