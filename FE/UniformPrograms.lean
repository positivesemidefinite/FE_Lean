module
public import FE.TopologyBounds
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A single pair of gate generators for all polynomial ranges. Neither
generator takes the observer clock as input. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs AnyInput Topology
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2300000
variable {κ c₀ u : ℕ} {sel : Bool} (D : Construction κ c₀ u sel)
variable {α : Type} {e : α → Complexity.Tree} {p : α → Index}

open Shared Filter
variable {ρ : ℝ}

theorem uniform_programs (h : D.Samplers) (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) :
    ∃ (F : ∀ i : Index, Program (D.core i).seed)
      (G : ∀ x : Request, Program ((D.core x.1).reader x.2)),
      PublicTopology enc F ∧ PublicTopology enc G ∧
      (∀ i, ∃ h : (F i).n = len (PublicWires u sel i), ∀ r t j,
        (F i).input r t j = (Small.ordered (X := PublicWires u sel i) le_rfl).write
          (fillPublic u sel i r t) (Fin.cast h j)) ∧
      (∀ x, ∃ h : (G x).n = len (SecretWires u sel x.1 x.2), ∀ r t j,
        (G x).input r t j = (Small.ordered (X := SecretWires u sel x.1 x.2) le_rfl).write
          (fillSecret u sel x.1 x.2 r t) (Fin.cast h j)) ∧
      ∀ c : ℕ, ∀ᶠ l : ℕ in atTop, ∀ n ≤ (l+2)^c,
        (F (l,n)).n + querySize (F (l,n)).f ≤ 2^a u (l,n) ∧
        ∀ f : Query n, querySize f ≤ (l+2)^c →
          (G ⟨(l,n),f⟩).n + querySize (G ⟨(l,n),f⟩).f ≤ 2^a u (l,n) := by
  have P : PTime enc (fun i : Index => i) := PTree.self
  have A : PTime enc (fun x : Request => x.1) := PTree.self.fst
  have B : PTime enc (fun x : Request => x.2) := PTree.self.snd
  obtain ⟨F,hF,wF⟩ := D.sender_topology h P
  obtain ⟨G,hG,wG⟩ := D.reader_topology h A B
  refine ⟨F,G,hF,hG,wF,wG,fun c => ?_⟩
  obtain ⟨d,hD⟩ := request_bound
  obtain ⟨b,hb⟩ := topology_bound hF
  obtain ⟨k,hk⟩ := topology_bound hG
  let L := fun l : ℕ => 2*l + 6*(l+2)^c + 10
  have poly : PolyBounded L := by unfold L; fun_prop
  filter_upwards [below_tag hr hr' hu (show PolyBounded (fun l => L l ^ b) by fun_prop),
    below_tag hr hr' hu (show PolyBounded (fun l => (L l ^ d + 1)^k) by fun_prop)] with l S R
  intro n hn
  constructor
  · refine (hb (l,n)).trans ((Nat.pow_le_pow_left ?_ b).trans S)
    change (Complexity.Tree.node (enc l) (enc n)).size + 1 ≤ L l
    simp only [Complexity.Tree.size,size_enc_nat,L]; omega
  · intro f hf
    let x : Request := ⟨(l,n),f⟩
    refine (hk x).trans ((Nat.pow_le_pow_left (Nat.add_le_add_right ((hD x).trans
      (Nat.pow_le_pow_left ?_ d)) 1) k).trans R)
    change (Complexity.Tree.node (.node (enc l) (enc n)) (.node (enc f.1) (enc f.2.1))).size + 1 ≤ L l
    simp only [Complexity.Tree.size,size_enc_nat,L]
    unfold querySize at hf
    omega

end CompactFE.Dynamic.Construction
