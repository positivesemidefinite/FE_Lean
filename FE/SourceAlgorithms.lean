module
public import FE.SourcePrinting
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! End-to-end reduction to the deterministic compiler. The assignments
of both modes must be generated for the constructions satisfying the
bounds used in the proof of security. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs AnyInput ThreeXors.Paper
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2300000
variable {κ c₀ a₀ u z : ℕ} {sel : Bool} {ρ : ℝ}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)

theorem source_algorithms (ho : ObfuscationWorks κ c₀ a₀ z O) (h : D.CompilerTime a₀) :
    D.Algorithms O := by
  have P := D.source_printing O ho h
  refine ⟨P,?_,?_⟩
  · let A := Σ i : Index, Str ((D.sender i).print O).width × Str (a u i)
    have p : PTime enc (fun x : A => x.1) := PTree.self.fst
    have v : PTime enc (fun x : A => x.2) := PTree.self.snd
    have W := h.publicWire p (fun x => x.2.2) v.snd
    exact (Method.eval_time _ ho W (fun x => x.2.1) v.fst).polyTime
  · let A := Σ i : Index, ReadInput u i
    have p : PTime enc (fun x : A => x.1) := PTree.self.fst
    have v : PTime enc (fun x : A => x.2) := PTree.self.snd
    have W := h.secretWire p (fun x => x.2.1) v.fst (fun x => x.2.2.2) v.snd.snd
    have L := D.reader_width_time O P.keyPrinter p v.fst
    have bits : PTime enc (fun x : A => unstring (D.keyJob O x.1 x.2.1).width x.2.2.1) := by
      unfold unstring
      ptime
    have V := Method.eval_time _ ho W _ bits
    have S := sheet_space p.snd v.fst (Machine.long (dims p u sel).2)
    exact ((store_time S V.fst).pair V.snd).polyTime

theorem satisfies_of_compiler (hk : 0 < κ) (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ)
    (lwe : Assumption21 ρ) (ho : ObfuscationWorks κ c₀ a₀ z O)
    (h : D.Costed O) (comp : D.CompilerTime a₀) : Satisfies (D.family O) :=
  D.algorithms_suffice O hk hr hr' hu lwe ho h (D.source_algorithms O ho comp)

def CompilerExists :=
  ∀ (κ c₀ a₀ z u : ℕ) (O : Obf κ c₀ a₀), 0 < κ → ObfuscationWorks κ c₀ a₀ z O →
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 → 2 < (u:ℝ)*ρ → ∀ sel : Bool,
      ∃ D : Construction κ c₀ u sel, D.Costed O ∧ D.CompilerTime a₀

theorem theorem41_of_compiler (compiler : CompilerExists) : Target.Theorem41 := by
  intro ρ hr hr' lwe
  obtain ⟨κ,hκ,c₀,a₀,z,O,hO⟩ := provider
  obtain ⟨u,h⟩ := exists_nat_gt (2/ρ)
  have hu := (div_lt_iff₀ hr).mp h
  refine ⟨u,?_,fun sel => ?_⟩
  · rw [Rat.cast_natCast,div_lt_iff₀ hr]; linarith
  · obtain ⟨D,cost,time⟩ := compiler κ c₀ a₀ z u O hκ hO ρ hr hr' hu sel
    exact ⟨D.family O,D.satisfies_of_compiler O hκ hr hr' hu lwe hO cost time⟩

end CompactFE.Dynamic.Construction
