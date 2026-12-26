module
public import FE.MethodChoice
@[expose] public section
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CompactFE.Topology
open Dynamic Target Complexity Cryptography AnyInput Filter Shared ThreeXors.Paper Machine Small
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2600000
variable {κ c₀ a₀ z u : ℕ} {O : Obf κ c₀ a₀} {ρ : ℝ} {G : Generator u}
    {α : Type} {e : α → Complexity.Tree} {p : α → ℕ} {i : α → Index}
    {I Y : α → Type} {run : ∀ s, I s → Str (p s) → Y s}
    {F : ∀ s, Program (run s)} {E : ∀ s, Extension κ c₀ (run s)}
variable [∀ s, Coded (I s)] [∀ s, Coded (Y s)] [∀ s, Bits (Y s)]
variable {J : ∀ s, Job κ c₀ (run s)} {M : ∀ s, Method κ c₀ (run s)}
    {t : ℕ} {β : Type} {d : β → Complexity.Tree} {φ : β → α}

theorem same_string {m n : ℕ} (h : m = n) (v : Str m) (w : Str n)
    (H : ∀ j, v j = w (Fin.cast h j)) : enc v = enc w := by
  subst m
  exact congrArg enc (funext H)

variable {X : α → Type} [∀ s, Coded (X s)] [∀ s, Bits (X s)] [∀ s, Coded (Idx (X s))]
    [∀ s, AddCommGroup (X s)] [∀ s, LinearBits (X s)]
theorem with_filling (above : Above G O t) (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ)
    (hi : PTime e i) (hp : PTime e p)
    {fill : ∀ s, I s → Str (p s) → X s} (gen : Generates e run fill)
    (direct : ∃ J : ∀ s, Job κ c₀ (run s), Direct e a₀ (fun s => Construction.power u (i s)) J)
    (pos : ∀ s, 0 < p s) (fits : ∀ s, p s ≤ b u (i s)) (sx : PSpace e X)
    (hf : PTime (ext (ext e I) fun u => Str (p u.1)) fun v => fill v.1.1 v.1.2 v.2) :
    ∃ M : ∀ s, Method κ c₀ (run s), Choice e O u i M := by
  obtain ⟨F,hF,A⟩ := gen
  obtain ⟨J,jd⟩ := direct
  choose eq H using A
  refine choose_method above hr hr' hu hi hp hF jd pos fits ?_
  let B := Σ r : Σ s, I s, Str (p r.1)
  let d := ext (ext e I) fun u => Str (p u.1)
  have P : PTree d (fun v : B => e v.1.1) := PTree.self.fst.fst
  have W := write_time (sx.pull (fun v : B => v.1.1) P)
    ((PTime.len sx.idx).pull (fun v : B => v.1.1) P) (fun _ => le_rfl) hf
  exact PTree.congr W (fun v => same_string (eq v.1.1) _ _ (H _ _ _))

end CompactFE.Topology
