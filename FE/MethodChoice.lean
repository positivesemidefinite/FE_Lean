module
public import FE.CombinedTime
public import FE.FilledTopology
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


structure Choice (e : α → Complexity.Tree) (O : Obf κ c₀ a₀) (u : ℕ) (i : α → Index)
    (M : ∀ s, Method κ c₀ (run s)) : Prop where
  scale : ∀ s, (M s).scale (Construction.scale u (i s)) (b u (i s))
  large : ∃ t c : ℕ, ∀ s, t ≤ a u (i s) → ((e s).size+1)^c ≤ 2^a u (i s) →
    (M s).Built u (a u (i s)) ∧ (M s).PrintSize O (a u (i s))
  compiled : ∀ {β : Type} {d : β → Complexity.Tree} (φ : β → α), (PTree d fun s => e (φ s)) →
    ∀ x : ∀ s, I (φ s), PTime d x → Method.Compiled (fun s => M (φ s)) d a₀ x
  adapted : ∀ {β : Type} {d : β → Complexity.Tree} (φ : β → α), (PTree d fun s => e (φ s)) →
    ∀ x : ∀ s, Str (p (φ s)), PTime d x → Method.Adapted (fun s => M (φ s)) d a₀ x

theorem choose_method (above : Above G O t) (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ)
    (hi : PTime e i) (hp : PTime e p) (hF : PublicTopology e F)
    (jd : Direct e a₀ (fun s => Construction.power u (i s)) J)
    (pos : ∀ s, 0 < p s) (fits : ∀ s, p s ≤ b u (i s)) (hf : Filling e F) :
    ∃ M : ∀ s, Method κ c₀ (run s), Choice e O u i M := by
  obtain ⟨M,h⟩ := combine above i F J pos fits
  have B := hF.1.addNat ((show PTime e (fun s => (F s).f.2.1) from (PTree.snd hF.2.1).fst).addNat
    (show PTime e (fun s => (F s).f.1) from PTree.fst hF.2.1))
  obtain ⟨c,hc⟩ := B.pbound
  exact ⟨M,h.scale jd fits,⟨t,c,fun s ht hw => h.built ht ((hc s).trans hw)⟩,
    fun φ hφ _ hx => h.compiled hr hr' hu hi hp hF jd hφ hf hx,
    fun φ hφ _ hx => h.adapted hr hr' hu hi hp hF jd hφ hx⟩

theorem Choice.width (h : Choice e O u i M) (hp : PTime e p) :
    PTime e (fun s => ((M s).print O).width) := by
  have z : PTime e (fun s => (0 : Str (p s))) := .lam (.fin hp) (.const 0)
  obtain ⟨c,hc,⟨J,H,hj,hl,_⟩,⟨E,L,he,_⟩⟩ := h.adapted id PTree.self _ z
  apply hc.branch
  · let Q := fun s : Subtype c => M (id s.1)
    change PTime (sub e c) fun s => ((Q s).print O).width
    rw [show Q = _ from H]
    exact PTime.len ((PSpace.cube hl).prod (.cube hl)).idx
  · let Q := fun s : {s // ¬c s} => M (id s.1)
    change PTime (sub e fun s => ¬c s) fun s => ((Q s).print O).width
    rw [show Q = _ from L]
    exact Extension.width_time E he O

theorem Choice.eval [∀ s, Coded (Idx (Y s))] (h : Choice e O u i M) (hp : PTime e p)
    (ho : ObfuscationWorks κ c₀ a₀ z O) (sy : PSpace e Y) :
    ∃ c : ℕ, ∀ s, HasCirc (Function.uncurry ((M s).print O).eval) (((e s).size+1)^c) := by
  let X := fun s => Str ((M s).print O).width × Str (p s)
  have V : PTime (ext e X) (fun u => u.2) := PTime.var
  have A := h.adapted Sigma.fst PTree.self.fst _ V.snd
  obtain ⟨_,⟨c,hc⟩,H⟩ := PTime.hasCirc (f := fun s => Function.uncurry ((M s).print O).eval)
    (Method.eval_time _ ho A _ V.fst) ((PSpace.cube (h.width hp)).prod (.cube hp)) sy
  exact ⟨c,fun s => (H s).mono (hc s)⟩

end CompactFE.Topology
