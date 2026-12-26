module
public import FE.Chosen
@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! All size bounds refer to the very same methods that the algorithms
compute. Only the eventual gate-count estimates depend on the clock. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs AnyInput Topology ThreeXors.Paper Filter Shared
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {κ c₀ a₀ z u t : ℕ} {sel : Bool} {ρ : ℝ} {O : Obf κ c₀ a₀}
variable {G : Topology.Generator u} {α : Type} {e : α → Complexity.Tree} {p : α → Index}

variable {D : Construction κ c₀ u sel}

theorem public_lengths (u : ℕ) (sel : Bool) :
    PTime (publicView sel) (a u) ∧ PTime (publicView sel) (k u sel) := by
  have P : PTime (publicView sel) (publicIndex sel) := PTree.self
  obtain ⟨S,L⟩ := dims P u sel
  cases sel <;> exact ⟨Machine.short S,Machine.long L⟩

theorem public_allowance (sel : Bool) (c : ℕ) (i : Index) :
    ((publicView sel i).size+1)^c ≤ allowance sel (2*c) i := by
  unfold allowance
  rw [pow_mul]
  exact Nat.pow_le_pow_left (publicSize sel i) c

theorem UniformChoice.width (H : D.UniformChoice O) :
    ∃ c : ℕ, ∀ i, (D.family O).width i ≤ allowance sel c i := by
  obtain ⟨c,hc⟩ := (H.sender.width (public_lengths u sel).1).pbound
  exact ⟨2*c,fun i => (hc i).trans (public_allowance sel c i)⟩

theorem UniformChoice.evaluation (H : D.UniformChoice O)
    (ho : ObfuscationWorks κ c₀ a₀ z O) : D.EvaluationCost O := by
  obtain ⟨A,K⟩ := public_lengths u sel
  obtain ⟨c,hc⟩ := H.sender.eval A ho (.prod (.const F2) (.cube K))
  exact ⟨2*c,fun i => (hc i).mono (public_allowance sel c i)⟩

theorem UniformChoice.range (H : D.UniformChoice O)
    (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) :
    D.Range (fun M => M.Built u) ∧ D.PrinterCost O := by
  obtain ⟨t,c,hc⟩ := H.sender.large
  obtain ⟨r,k,hk⟩ := H.reader.large
  obtain ⟨d,hD⟩ := request_bound
  have both : D.Range (fun M a => M.Built u a ∧ M.PrintSize O a) := by
    intro m
    let L := fun l : ℕ => 2*l + 6*(l+2)^m + 10
    have poly : PolyBounded L := by unfold L; fun_prop
    filter_upwards [(large_a hr hr' hu).eventually (eventually_ge_atTop (max t r)),
      below_tag hr hr' hu (show PolyBounded (fun l => L l ^ c) by fun_prop),
      below_tag hr hr' hu (show PolyBounded (fun l => (L l ^ d + 1)^k) by fun_prop)]
      with l T S R
    intro n hn
    obtain ⟨ht,hr⟩ := max_le_iff.mp T
    constructor
    · refine hc (l,n) ht ((Nat.pow_le_pow_left ?_ c).trans S)
      change (Complexity.Tree.node (enc l) (enc (if sel then 0 else n))).size + 1 ≤ L l
      cases sel <;> simp only [Complexity.Tree.size,size_enc_nat,L,Bool.false_eq_true,if_false,if_true] <;> omega
    · intro f hf
      let x : Request := ⟨(l,n),f⟩
      refine hk x hr ((Nat.pow_le_pow_left (Nat.add_le_add_right ((hD x).trans
        (Nat.pow_le_pow_left ?_ d)) 1) k).trans R)
      change (Complexity.Tree.node (.node (enc l) (enc n)) (.node (enc f.1) (enc f.2.1))).size + 1 ≤ L l
      simp only [Complexity.Tree.size,size_enc_nat,L]
      unfold querySize at hf
      omega
  constructor
  · intro m
    filter_upwards [both m] with l hl
    exact fun n hn => ⟨(hl n hn).1.1,fun f hf => ((hl n hn).2 f hf).1⟩
  · intro m
    filter_upwards [both m] with l hl
    exact fun n hn => ⟨(hl n hn).1.2,fun f hf => ((hl n hn).2 f hf).2⟩

theorem UniformChoice.costed (H : D.UniformChoice O)
    (ho : ObfuscationWorks κ c₀ a₀ z O) (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) :
    D.Costed O := by
  obtain ⟨built,print⟩ := H.range hr hr' hu
  exact ⟨⟨⟨H.samplers,H.scales,built⟩,H.width⟩,print,H.evaluation ho⟩

end CompactFE.Dynamic.Construction
