module
public import FE.ReadFits
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The tag, sender and reader bounds are consequences of the two uniform
printers. Four further tests concern punctured programs or garbled data.
They must hold for the same construction at the same clock. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Programs Concrete Filter Dialogue Local ThreeXors.Paper
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2300000

variable {κ c₀ a₀ u : ℕ} {sel : Bool} {ρ : ℝ}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)

abbrev testCode (i : Index) (S Q : ℕ) :=
  (D.core i).tests (D.publicJob O i) (D.keyJob O i) S Q

structure Further (i : Index) (S Q : ℕ) {W : ℕ} (st : Step i.2 W) : Prop where
  shared : ∀ bit m t (j : IDs Q i.1),
    Testable S ((D.testCode O i S Q).rootTest (D.controller O i Q st) bit m t j)
  tape : ∀ bit m t (j : IDs Q i.1) z p w,
    let T := D.testCode O i S Q
    FitsAt T.tapeTests (T.watch (D.controller O i Q st) bit Q m z t w)
      (fun h => T.after p w (j h)) (fun _ => T.missing t)
  mask : ∀ j : IDs Q i.1, Function.Injective j → ∀ m z t p v y bit,
    let T := D.testCode O i S Q
    Testable S (fun pad => Literals.rows T.P j (T.fiber (D.controller O i Q st) Q m z t v)
      T.tables (T.literalPost p t j) (side bit v) y (transpose pad))
  tables : ∀ j : IDs Q i.1, Function.Injective j → ∀ m z t p v y bit,
    let T := D.testCode O i S Q
    FitsAt T.tableTests (T.fiber (D.controller O i Q st) Q m z t v y)
      (Literals.release T.P j (T.literalPost p t j) y)
      (fun _ => Literals.selected T.tables (side bit v))

def FurtherCost (ρ : ℝ) :=
  ∀ c : ℕ, ∀ᶠ l : ℕ in atTop, ∀ n ≤ (l+2)^c, ∀ W ≤ (l+2)^c, ∀ st : Step n W,
    HasCirc st ((l+2)^c) →
    D.Further O (l,n) (hardness ρ (shortDim u (l,n))) ((l+2)^c) st

theorem controller_of_printers (h : D.Narrow O) (printer : PPT (D.printReader O))
    (pub : PPT (D.printPublic O)) (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ)
    (other : D.FurtherCost O ρ) : D.ControllerCost O ρ := by
  intro c
  filter_upwards [D.tag_eventually O h printer pub hr hr' hu c,
    D.send_eventually O h printer hr hr' hu c,D.read_budget O h printer hr hr' hu c,
    other c] with l tag send read rest
  intro n hn
  constructor
  intro W hw step hs
  have H := rest n hn W hw step hs
  refine ⟨fun bit => ?_,H.mask,H.tables⟩
  refine ⟨?_,tag n hn W hw step hs bit,send n hn W hw step hs bit,?_,H.shared bit,H.tape bit⟩
  · intro pk
    exact (Target.clock step ((l+2)^c) 0 (buffer W pk)).1 _ le_rfl
  · intro m r t j z
    exact D.read_fits O (read n hn W hw step hs bit r t j) hw m z

theorem checked_family (hk : 0 < κ) (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ)
    (lwe : Assumption21 ρ) {z : ℕ} (ho : ObfuscationWorks κ c₀ a₀ z O)
    (h : D.Costed O) (alg : D.UniformPrograms O) (tests : D.FurtherCost O ρ) :
    Satisfies (D.family O) := by
  have m := D.program_machines O h.1.1.samplers alg
  have sec := D.controller_of_printers O h.1 alg.keyPrinter alg.publicPrinter hr hr' hu tests
  exact ⟨D.machines_uniform O h.1 m h.2.2,(D.built_correct O hr hr' hu ho h.1.1).1,
    D.security_from_costs O hk hr hr' hu lwe ho h.1.1 h.2.1 sec⟩

theorem reduced_families (hr : 0 < ρ) (hr' : ρ < 1) (lwe : Assumption21 ρ) :
    ∃ u : ℕ, 1/ρ < ((u:ℚ):ℝ) ∧ ∃ κ > 0, ∃ c₀ a₀ z, ∃ O : Obf κ c₀ a₀,
      ObfuscationWorks κ c₀ a₀ z O ∧
      ∀ sel : Bool, (∃ D : Construction κ c₀ u sel, D.Costed O) ∧
        ∀ D : Construction κ c₀ u sel, D.Costed O →
          Correct (D.family O) ∧ D.Compact O ∧
          (D.UniformPrograms O → Uniform (D.family O)) ∧
          (PPT (D.printReader O) → PPT (D.printPublic O) → D.FurtherCost O ρ → Secure (D.family O)) ∧
          (D.UniformPrograms O → D.FurtherCost O ρ → Satisfies (D.family O)) := by
  obtain ⟨κ,hκ,c₀,a₀,z,O,hO⟩ := provider
  obtain ⟨u,h⟩ := exists_nat_gt (2/ρ)
  have hu := (div_lt_iff₀ hr).mp h
  refine ⟨u,?_,κ,hκ,c₀,a₀,z,O,hO,fun sel =>
    ⟨with_printers hκ hO hr hr' hu sel,fun D hD => ?_⟩⟩
  · rw [Rat.cast_natCast,div_lt_iff₀ hr]; linarith
  · exact ⟨(D.built_correct O hr hr' hu hO hD.1.1).1,D.compact_of_costed O hD,
      fun alg => D.machines_uniform O hD.1 (D.program_machines O hD.1.1.samplers alg) hD.2.2,
      fun key pub other => D.security_from_costs O hκ hr hr' hu lwe hO hD.1.1 hD.2.1
        (D.controller_of_printers O hD.1 key pub hr hr' hu other),
      D.checked_family O hκ hr hr' hu lwe hO hD⟩

end CompactFE.Dynamic.Construction
