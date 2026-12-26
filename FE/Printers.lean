module
public import FE.JointCompiler
public import FE.Families
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A single family with a gate bound for printing every item needed
by every polynomially bounded sequence of requests. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Shared Complexity Cryptography Filter ThreeXors.Paper Topology Core
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 4200000
variable {κ c₀ a₀ z u w p x k : ℕ} {sel : Bool} {ρ : ℝ} {I : Type} {run : I → Str x → Lbl k}


variable {O : Obf κ c₀ a₀}
def Produces (O : Obf κ c₀ a₀) (u a : ℕ) :=
  ∀ {p : ℕ} {I Y : Type} [Bits Y] {run : I → Str p → Y} (F : Program run),
    0 < p → p ≤ 2*a → F.n + querySize F.f ≤ 2^a →
    ∃ E : Extension κ c₀ run, Realizes E F u a ∧ E.PerItem O (2*a) ∧
      (∀ j, Wired (E.jobs j)) ∧ (IsProj F.read → IsProj E.read)

section
variable {Y : Type} {run' : I → Str p → Y}
theorem choose_print (O : Obf κ c₀ a₀) [Bits Y] [AddCommGroup Y] [LinearBits Y] (s : Setting κ c₀)
    (F : Program run') (x u : ℕ) (h : 0 < p) (e : p ≤ 2*x) :
    ∃ M : Method κ c₀ run', M.scale (Nat.clog 2 (6*(2*x))) (2*x) ∧
      (Produces O u x → F.n + querySize F.f ≤ 2^x → M.Built u x ∧ M.PrintSize O x) := by
  by_cases ok : Produces O u x ∧ F.n + querySize F.f ≤ 2^x
  · obtain ⟨E,hE,cost,_⟩ := ok.1 F h e ok.2
    exact ⟨.expanded E,hE.fail,fun _ _ => ⟨⟨F,hE⟩,cost⟩⟩
  · obtain ⟨J,H,L⟩ := finiteJob s (Nat.clog 2 (6*(2*x))) h run'
    exact ⟨.direct J,⟨H,L.le.trans e⟩,fun a b => (ok ⟨a,b⟩).elim⟩

end

end CompactFE.Dynamic.Construction
