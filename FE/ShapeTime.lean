module
public import FE.ExtensionTime
public import FE.ParametersTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! For the selected jobs, the only public topology data required
to compute the layout and its item lengths are the input arity and
the circuit. All numerical scheduling follows from the existing bounds. -/
noncomputable section
namespace CompactFE.Dynamic.Extension
open Target Complexity Cryptography Machine Topology AnyInput ThreeXors.Paper
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2300000
variable {α : Type} {e : α → Complexity.Tree} {κ c₀ a₀ z : ℕ} {O : Obf κ c₀ a₀}
    {I Y : α → Type} {p : α → ℕ} {run : ∀ i, I i → Str (p i) → Y i}
    (E : ∀ i, Extension κ c₀ (run i))

variable {u : ℕ} {ρ : ℝ} {i : α → Index} {F : ∀ a, Program (run a)}
theorem shape_time (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ)
    (hi : PTime e i) (hp : PTime e p)
    (h : ∀ a, Realizes (E a) (F a) u (Target.a u (i a))) (a₀ : ℕ)
    (hn : PTime e fun a => (E a).n) (hf : PTime e fun a => (E a).f) :
    ShapeTime E e a₀ := by
  let J := Lines E
  let P := fun s : Σ a, J a => ((E s.1).jobs s.2).p
  have H (s : Σ a, J a) : Dynamic.Selected (P s) (20*(2*Target.a u (i s.1))) := by
    rw [← (h s.1).exponent]
    exact (h s.1).inner s.2
  have b : PTime e (fun a => 2*Target.a u (i a)) :=
    (PTime.const 2).mulNat (Machine.short (dims hi u false).1)
  have L := Machine.dimension u b (fun a => by
    have H : 0 < Target.a u (i a) := (Construction.shortDraw u _).bits
    omega)
  exact ⟨hn,L.congr (fun a => (h a).dimension),hf,
    parameter_time (P := P) hi.weaken hp.weaken H (fun s => ((h s.1).parameters s.2).1)
      (fun s => ((h s.1).parameters s.2).2),
    publication_time (P := P) hi.weaken a₀ hr hr' hu H⟩
end CompactFE.Dynamic.Extension
