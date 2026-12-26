module
public import FE.LiteralFits
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Every controller test at the hardness bound. Uniform printing covers
both versions of the public job and both versions of the reader job. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs Concrete Filter Dialogue Local ThreeXors.Paper
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2600000
variable {κ c₀ a₀ u : ℕ} {sel : Bool} {ρ : ℝ}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)

theorem further_of_printing (h : D.Narrow O) (key : PPT (D.puncturedKey O))
    (pub : PPT (D.puncturedPublic O)) (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) :
    D.FurtherCost O ρ := by
  intro c
  filter_upwards [D.shared_eventually O h key pub hr hr' hu c,
    D.tape_budget O h key hr hr' hu c,D.literal_budget O h key hr hr' hu c] with l shared tape lit
  intro n hn W hw st hs
  have H := lit n hn W hw st hs
  refine ⟨shared n hn W hw st hs,?_,?_,?_⟩
  · intro bit m t j z p w
    exact D.tape_fits O (tape n hn W hw st hs bit p w t j) hw m z
  · intro j _ m z t p v y bit
    exact (H v p t y (side bit v) j).mask (buffer W (m,z))
  · intro j _ m z t p v y bit
    exact D.table_fits O (H v p t y (side bit v) j) hw m z

structure Printing : Prop where
  publicPrinter : PPT (D.printPublic O)
  keyPrinter : PPT (D.printReader O)
  cutPublic : PPT (D.puncturedPublic O)
  cutKey : PPT (D.puncturedKey O)

structure Algorithms : Prop extends D.Printing O where
  seed : Efficient (D.Evaluation O)
  reader : Efficient (D.readProgram O)

theorem all_controllers (h : D.Narrow O) (alg : D.Printing O) (hr : 0 < ρ) (hr' : ρ < 1)
    (hu : 2 < (u:ℝ)*ρ) : D.ControllerCost O ρ :=
  D.controller_of_printers O h alg.keyPrinter alg.publicPrinter hr hr' hu
    (D.further_of_printing O h alg.cutKey alg.cutPublic hr hr' hu)

theorem printing_secure (hk : 0 < κ) (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ)
    (lwe : Assumption21 ρ) {z : ℕ} (ho : ObfuscationWorks κ c₀ a₀ z O)
    (h : D.Costed O) (alg : D.Printing O) : Secure (D.family O) :=
  D.security_from_costs O hk hr hr' hu lwe ho h.1.1 h.2.1
    (D.all_controllers O h.1 alg hr hr' hu)

theorem algorithms_suffice (hk : 0 < κ) (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ)
    (lwe : Assumption21 ρ) {z : ℕ} (ho : ObfuscationWorks κ c₀ a₀ z O)
    (h : D.Costed O) (alg : D.Algorithms O) : Satisfies (D.family O) :=
  D.checked_family O hk hr hr' hu lwe ho h
    ⟨alg.publicPrinter,alg.keyPrinter,alg.seed,alg.reader⟩
    (D.further_of_printing O h.1 alg.cutKey alg.cutPublic hr hr' hu)

theorem algorithm_families (hr : 0 < ρ) (hr' : ρ < 1) (lwe : Assumption21 ρ) :
    ∃ u : ℕ, 1/ρ < ((u:ℚ):ℝ) ∧ ∃ κ > 0, ∃ c₀ a₀ z, ∃ O : Obf κ c₀ a₀,
      ObfuscationWorks κ c₀ a₀ z O ∧
      ∀ sel : Bool, (∃ D : Construction κ c₀ u sel, D.Costed O) ∧
        ∀ D : Construction κ c₀ u sel, D.Costed O →
          Correct (D.family O) ∧ D.Compact O ∧
          (D.Printing O → Secure (D.family O)) ∧
          (D.Algorithms O → Satisfies (D.family O)) := by
  obtain ⟨κ,hκ,c₀,a₀,z,O,hO⟩ := provider
  obtain ⟨u,h⟩ := exists_nat_gt (2/ρ)
  have hu := (div_lt_iff₀ hr).mp h
  refine ⟨u,?_,κ,hκ,c₀,a₀,z,O,hO,fun sel =>
    ⟨with_printers hκ hO hr hr' hu sel,fun D hD => ?_⟩⟩
  · rw [Rat.cast_natCast,div_lt_iff₀ hr]; linarith
  · exact ⟨(D.built_correct O hr hr' hu hO hD.1.1).1,D.compact_of_costed O hD,
      D.printing_secure O hκ hr hr' hu lwe hO hD,D.algorithms_suffice O hκ hr hr' hu lwe hO hD⟩

end CompactFE.Dynamic.Construction
