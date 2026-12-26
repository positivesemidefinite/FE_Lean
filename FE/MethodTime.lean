module
public import FE.Method
public import FE.ExtensionTime
public import FE.BranchTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Sufficiency of deterministic compilation. The branch and all
parameters, descriptions and wire adapters are computed from the actual
input. Both modes use the same obfuscation provider. -/
noncomputable section
namespace CompactFE.Dynamic.Method
open Target Complexity Cryptography Machine Topology AnyInput ThreeXors.Paper
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2300000
variable {α : Type} {e : α → Complexity.Tree} {κ c₀ a₀ z : ℕ} {O : Obf κ c₀ a₀}
    {I Y : α → Type} {p : α → ℕ} {run : ∀ i, I i → Str (p i) → Y i}
    (M : ∀ i, Method κ c₀ (run i))

def Compiled (e : α → Complexity.Tree) (a₀ : ℕ) (x : ∀ i, I i) :=
  ∃ c : α → Prop, PDec e c ∧
    (∃ J : ∀ i : Subtype c, Job κ c₀ (run i.1),
      (fun i : Subtype c => M i.1) = (fun i => .direct (J i)) ∧
      PTime (sub e c) (fun i => (J i).p) ∧
      PTime (sub e c) (fun i => (J i).p.length a₀) ∧
      PTime (sub e c) (fun i => (J i).compile.code (x i.1))) ∧
    (∃ E : ∀ i : {i // ¬c i}, Extension κ c₀ (run i.1),
      (fun i : {i // ¬c i} => M i.1) = (fun i => .expanded (E i)) ∧
      Extension.ShapeTime E (sub e fun i => ¬c i) a₀ ∧
      Extension.Descriptions E (sub e fun i => ¬c i) (fun i => x i.1))

theorem issue_time (ho : ObfuscationWorks κ c₀ a₀ z O)
    {x : ∀ i, I i} (h : Compiled M e a₀ x) :
    Sample e fun i => ((M i).print O).issue (x i) := by
  obtain ⟨c,hc,⟨J,H,hp,hl,hj⟩,⟨E,G,he,hd⟩⟩ := h
  apply Sample.branch hc
  · let Q := fun i : Subtype c => M i.1
    change Sample (sub e c) fun i => ((Q i).print O).issue (x i.1)
    rw [show Q = _ from H]
    exact job_issue J ho hp hl (x := fun i => x i.1) hj
  · let Q := fun i : {i // ¬c i} => M i.1
    change Sample (sub e fun i => ¬c i) fun i => ((Q i).print O).issue (x i.1)
    rw [show Q = _ from G]
    exact Extension.issue_time E ho he hd

theorem width_time (O : Obf κ c₀ a₀) {x : ∀ i, I i} (h : Compiled M e a₀ x) :
    PTime e (fun i => ((M i).print O).width) := by
  obtain ⟨c,hc,⟨J,H,hp,hl,hj⟩,⟨E,G,he,hd⟩⟩ := h
  apply hc.branch
  · let Q := fun i : Subtype c => M i.1
    change PTime (sub e c) fun i => ((Q i).print O).width
    rw [show Q = _ from H]
    exact PTime.len ((PSpace.cube hl).prod (.cube hl)).idx
  · let Q := fun i : {i // ¬c i} => M i.1
    change PTime (sub e fun i => ¬c i) fun i => ((Q i).print O).width
    rw [show Q = _ from G]
    exact Extension.width_time E he O

variable [∀ i, Coded (Y i)]

def Adapted (e : α → Complexity.Tree) (a₀ : ℕ) (x : ∀ i, Str (p i)) :=
  ∃ c : α → Prop, PDec e c ∧
    (∃ J : ∀ i : Subtype c, Job κ c₀ (run i.1),
      (fun i : Subtype c => M i.1) = (fun i => .direct (J i)) ∧
      PTime (sub e c) (fun i => (J i).p) ∧
      PTime (sub e c) (fun i => (J i).p.length a₀) ∧
      PTime (sub e c) (fun i => (J i).compile.input (x i.1)) ∧
      PTime (ext (sub e c) fun i => Str (J i).p.t) (fun s => (J s.1).compile.output s.2)) ∧
    (∃ E : ∀ i : {i // ¬c i}, Extension κ c₀ (run i.1),
      (fun i : {i // ¬c i} => M i.1) = (fun i => .expanded (E i)) ∧
      Extension.ShapeTime E (sub e fun i => ¬c i) a₀ ∧
      Extension.WiringTime E (sub e fun i => ¬c i) (fun i => x i.1))

def Reads (e : α → Complexity.Tree) (O : Obf κ c₀ a₀) (x : ∀ i, Str (p i)) :=
  ∀ w : ∀ i, Str ((M i).print O).width, PTime e w →
    PTime e fun i => ((M i).print O).eval (w i) (x i)

theorem eval_time (ho : ObfuscationWorks κ c₀ a₀ z O)
    {x : ∀ i, Str (p i)} (h : Adapted M e a₀ x) :
    Reads M e O x := by
  obtain ⟨c,hc,⟨J,H,hp,hl,hj,hk⟩,⟨E,G,he,hd⟩⟩ := h
  have yes : Reads (fun i : Subtype c => M i.1) (sub e c) O (fun i => x i.1) := by
    rw [H]
    intro w hw
    exact job_eval J ho hp hl hw (x := fun i => x i.1) hj hk
  have no : Reads (fun i : {i // ¬c i} => M i.1) (sub e fun i => ¬c i) O (fun i => x i.1) := by
    rw [G]
    intro w hw
    exact Extension.eval_time E ho he hd hw
  intro w hw
  exact hc.branch (yes _ hw.restrict) (no _ hw.restrict)

end CompactFE.Dynamic.Method
