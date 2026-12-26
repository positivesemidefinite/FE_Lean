module
public import FE.SampleCost
public import FE.Factory
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The two concrete raw generator circuits. All constants in the
Gaussian table may be supplied as advice for these circuit bounds. -/
noncomputable section
namespace CompactFE.Interval
open Complexity Cryptography Binary Target Stretch Shared Filter
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {d u : ℕ}

def rawGates (d : ℕ) :=
  sampleGates d + work (d^8) (samples d) d

theorem raw_cost (hd : 0 < d) (hp : ∃ i : ℕ, d = 4^i) :
    HasCirc (fun v : State d => raw (sampler hd) v.1 v.2) (rawGates d) := by
  let P := State d × Reply d
  let g (x : P) := x.1.1.mulVec (seedEquiv d x.1.2).1 + x.2
  have H : HasCirc g (work (modulus d) (samples d) d) := by
    unfold work; conv_rhs => lhs; rw [← Fintype.card_fin (samples d)]
    apply HasCirc.pi_const
    intro i
    have V (j : Fin d) : IsProj (fun x : P => (seedEquiv d x.1.2).1 j) :=
      (IsProj.apply j).comp ((wire_seed d).comp IsProj.id.fst.snd).fst
    have W (j : Fin d) : IsProj (fun x : P => x.1.1 i j) := by
      intro k; exact Or.inl ⟨.inl (.inl ⟨i,j,k⟩),rfl⟩
    have S := sum_cost Finset.univ (fun j (x : P) => x.1.1 i j * (seedEquiv d x.1.2).1 j)
      (fun j => (pair_cost (·*·)).comp_proj ((W j).prodMk (V j)))
    rw [Finset.card_univ,Fintype.card_fin] at S
    have E : HasCirc (fun x : P => x.2 i) 0 := (IsProj.hasCirc (by unfold P; fun_prop))
    exact ((pair_cost (·+·)).comp (S.prodMk E)).mono (by omega)
  have he : modulus d = d^8 := by obtain ⟨j,rfl⟩ := hp; exact power_mod j
  conv at H => rhs; rw [he]
  exact ((sampler_cost hd hp).comp_proj ((wire_seed d).comp IsProj.id.snd).snd).share H

theorem raw_poly {f : ℕ → ℕ} (h : PolyBounded f)
    (hp : ∀ i, ∃ j : ℕ, 1 ≤ j ∧ f i = 4^j) :
    PolyBounded (fun i => rawGates (f i)) := by
  have ht : PolyBounded (fun i => coins (f i)) :=
    (seed_poly h hp).mono fun _ => Nat.le_add_left _ _
  unfold rawGates sampleGates scanStep precision subGates mulGates addGates work gate ell
  have hs := sample_poly h
  fun_prop

theorem local_circuit (u : ℕ) : ∀ᶠ b : ℕ in atTop, ∀ h : 0 < dim u b,
    HasCirc (fun v : State (dim u b) => raw (sampler h) v.1 v.2) (2^b) := by
  have H := dim_poly (u := u) (d := fun i => i+1) (by fun_prop) (fun i => Nat.succ_pos i)
  have hp := raw_poly H (fun _ => ⟨_,le_max_left _ _,rfl⟩)
  obtain ⟨a,ha⟩ := eventually_atTop.1 (Dynamic.Construction.beats_poly hp)
  filter_upwards [eventually_ge_atTop (a+1)] with b hb
  intro h
  have le := ha (b-1) (by omega)
  beta_reduce at le
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at le
  exact (raw_cost h ⟨_,rfl⟩).mono (le.trans (Nat.pow_le_pow_right (by decide) (by omega)))

end CompactFE.Interval
