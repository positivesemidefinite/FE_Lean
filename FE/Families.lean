module
public import FE.PublicWidth
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The strongest combined statement. Existence, correctness and both
length bounds have been proved. The remaining computational premises
are separated by which conclusion uses them. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Shared Complexity Cryptography Filter ThreeXors.Paper
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 4200000
variable {κ c₀ a₀ z u : ℕ} {sel : Bool} {ρ : ℝ}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)

def Lengths :=
  ∃ c : ℕ, ∀ i : Index,
    (samples (shortDim u i)*shortDim u i*ell (shortDim u i) + (D.family O).width i ≤ publicLimit sel c i) ∧
    b u i + i.2*(1+k u sel i) ≤ publicLimit sel c i

theorem lengths (h : D.Narrow O) : D.Lengths O := by
  obtain ⟨d,width⟩ := h.2
  obtain ⟨c,hc⟩ := limit (u := u) (sel := sel) d
  refine ⟨c,fun i => ?_⟩
  obtain ⟨x,y,_⟩ := perBit_bound (description u i.1) (k u sel i) (allowance sel d i) i.2
  exact ⟨le_trans (Nat.add_le_add (Nat.le_add_right _ _) (width i)) (x.trans (hc i)),
    le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) _) (y.trans (hc i))⟩

def EvaluationCost :=
  ∃ d : ℕ, ∀ i, HasCirc (D.Evaluation O i) (allowance sel d i)

def PrinterCost := D.Range fun M => M.PrintSize O

def ControllerCost (ρ : ℝ) :=
  ∀ c : ℕ, ∀ᶠ l : ℕ in atTop, ∀ n ≤ (l+2)^c, D.TestsCost O ρ (l,n) ((l+2)^c)

theorem machines_uniform (h : D.Narrow O) (mach : D.Machines O) (ev : D.EvaluationCost O) :
    Uniform (D.family O) := by
  obtain ⟨d,width⟩ := h.2
  obtain ⟨e,seed⟩ := ev
  have grow (i : Index) : allowance sel d i ≤ allowance sel (d+e) i :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have up (i : Index) : allowance sel e i ≤ allowance sel (d+e) i :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨mach.setup,mach.issue,mach.enc,mach.dec,D.concrete_compact O h.1.samplers
    (fun i => (width i).trans (grow i)) (fun i => (seed i).mono (up i))⟩

theorem security_from_costs (hk : 0 < κ) (hr : 0 < ρ) (hr' : ρ < 1)
    (hu : 2 < (u:ℝ)*ρ) (lwe : Assumption21 ρ) (obf : ObfuscationWorks κ c₀ a₀ z O)
    (h : D.Built) (print : D.PrinterCost O) (tests : D.ControllerCost O ρ) :
    Secure (D.family O) := by
  have inner := D.remove_scales (z := z) hk hr hr' hu lwe
    (D.schedule_of_costs O hr hr' hu (D.local_costs O hr hr' hu h print))
  apply D.secure hr hr' hu lwe obf h.scales
  obtain ⟨t,hard⟩ := eventually_atTop.1 lwe
  have loc : Method.From ρ t := fun j hj _ => hard j hj
  intro c
  obtain ⟨a,ha⟩ := outer_gates u sel
  obtain ⟨m,hm⟩ := polyBounded_iff_le_pow.mp
    (show PolyBounded fun i => (i+(i+2)^c+2)^a by fun_prop)
  obtain ⟨d,hd,hb⟩ := budgets (sel := sel) hr hr' hu c m
  refine ⟨d,?_⟩
  filter_upwards [hb,tests c,inner t c] with i hi ht hj
  intro n hn
  refine ⟨?_,?_,?_,hi n hn,⟨t,hj n hn,loc⟩,ht n hn⟩
  · unfold Accurate
    rw [h.samplers.short]
    exact Interval.residue_good _
  · unfold Accurate
    rw [h.samplers.long]
    exact Interval.residue_good _
  · rw [h.samplers.long]
    apply (Interval.raw_cost (lp _ _ _) ⟨_,rfl⟩).mono
    apply (ha _).2.trans
    apply le_trans _ ((hm i).trans (Nat.pow_le_pow_right (by omega) hd))
    unfold allowance size
    split <;> gcongr; omega

theorem families (hr : 0 < ρ) (hr' : ρ < 1) (lwe : Assumption21 ρ) :
    ∃ u : ℕ, 1/ρ < ((u:ℚ):ℝ) ∧ ∃ κ > 0, ∃ c₀ a₀ z, ∃ O : Obf κ c₀ a₀,
      ObfuscationWorks κ c₀ a₀ z O ∧
      ∀ sel : Bool, (∃ D : Construction κ c₀ u sel, D.Narrow O) ∧
        ∀ D : Construction κ c₀ u sel, D.Narrow O →
          Correct (D.family O) ∧ D.Lengths O ∧
          (∀ i, Fintype.card (Cipher u sel i) = 2^(b u i + i.2*(1+k u sel i))) ∧
          (D.PrinterCost O → D.ControllerCost O ρ → Secure (D.family O)) ∧
          (D.Machines O → D.EvaluationCost O → Uniform (D.family O)) ∧
          (D.Machines O → D.EvaluationCost O → D.PrinterCost O → D.ControllerCost O ρ → Satisfies (D.family O)) := by
  obtain ⟨κ,hκ,c₀,a₀,z,O,hO⟩ := provider
  obtain ⟨u,h⟩ := exists_nat_gt (2/ρ)
  have hu := (div_lt_iff₀ hr).mp h
  refine ⟨u,?_,κ,hκ,c₀,a₀,z,O,hO,fun sel =>
    ⟨narrow hκ O hr hr' hu sel,fun D hD => ?_⟩⟩
  · rw [Rat.cast_natCast,div_lt_iff₀ hr]; linarith
  · obtain ⟨hc,hl⟩ := D.built_correct O hr hr' hu hO hD.1
    have sec := D.security_from_costs O hκ hr hr' hu lwe hO hD.1
    have mach := D.machines_uniform O hD
    exact ⟨hc,D.lengths O hD,hl,sec,mach,fun m e p c => ⟨mach m e,hc,sec p c⟩⟩

end CompactFE.Dynamic.Construction
