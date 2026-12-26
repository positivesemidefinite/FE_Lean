module
public import FE.ChoiceCost
public import FE.SourceAlgorithms
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Compact functional encryption with an unbounded request interface.
Both choices of the security game use the same exponent. -/
noncomputable section
namespace CompactFE

theorem Dynamic.Construction.compiler_exists : Dynamic.Construction.CompilerExists := by
  intro κ c₀ a₀ z u O hk ho ρ hr hr' hu sel
  have pos : 0 < u := Nat.pos_of_ne_zero (fun e => by norm_num [e] at hu)
  obtain ⟨G,t,h⟩ := Topology.above hk pos ho
  obtain ⟨s⟩ := ThreeXors.Paper.settings_exist κ c₀
  obtain ⟨D,H⟩ := Dynamic.Construction.uniform_choice s sel h hr hr' hu
  exact ⟨D,H.costed ho hr hr' hu,H.compiler⟩

/-- Compact functional encryption for circuits with the assumptions, games,
and uniformity requirements of the target. -/
theorem theorem41 : Target.Theorem41 :=
  Dynamic.Construction.theorem41_of_compiler Dynamic.Construction.compiler_exists

end CompactFE
