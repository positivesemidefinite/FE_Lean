module
public import FE.Combined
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

def Filling (e : α → Complexity.Tree) (F : ∀ s, Program (run s)) :=
  PTime (ext (ext e I) fun u => Str (p u.1)) fun v => (F v.1.1).input v.1.2 v.2

theorem Combined.compiled (h : Combined G O i F J M t)
    (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ)
    (hi : PTime e i) (hp : PTime e p) (hF : PublicTopology e F)
    (jd : Direct e a₀ (fun s => Construction.power u (i s)) J)
    (hφ : PTree d fun s => e (φ s))
    (hf : Filling e F) {x : ∀ s, I (φ s)} (hx : PTime d x) :
    Method.Compiled (fun s => M (φ s)) d a₀ x := by
  let c := fun s => ¬Fits F i t u (φ s)
  let yes := fun s : Subtype c => φ s.1
  let no := fun s : {s // ¬c s} => φ s.1
  have Yd : PTree (sub d c) (fun s => e (yes s)) := hφ.pull Subtype.val PTree.self
  have Nd : PTree (sub d fun s => ¬c s) (fun s => e (no s)) := hφ.pull Subtype.val PTree.self
  choose L same gen using fun s : {s // ¬c s} => h.expand (no s) (not_not.mp s.2)
  have shape := Generated.shape_time gen hr hr' hu (hi.pull no Nd) (hp.pull no Nd)
    (hF.pull no Nd)
  refine ⟨c,((fits_time t u hi hF).pull φ hφ).not,⟨fun s => J (yes s),
    funext (fun s => h.direct (yes s) s.2),jd.params.pull yes Yd,jd.lengths.pull yes Yd,?_⟩,
    ⟨L,funext same,shape,?_⟩⟩
  · exact jd.compiler.pull (fun s : Subtype c => ⟨yes s,x s.1⟩) (Yd.node hx.restrict)
  · let Q := fun s : {s // ¬c s} => Str (p (no s))
    have Z : PTree (sub d fun s => ¬c s) (fun s => ext e I ⟨no s,x s.1⟩) :=
      Nd.node hx.restrict
    exact Generated.code_time gen shape (hp.pull no Nd) (hi.pull no Nd)
      (x := fun s => x s.1) (hf.pull (fun v : Σ s, Q s => ⟨⟨no v.1,x v.1.1⟩,v.2⟩)
        (Z.ext_map (fun v => Str (p v.1))))

theorem Combined.adapted (h : Combined G O i F J M t)
    (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ)
    (hi : PTime e i) (hp : PTime e p) (hF : PublicTopology e F)
    (jd : Direct e a₀ (fun s => Construction.power u (i s)) J)
    (hφ : PTree d fun s => e (φ s))
    {x : ∀ s, Str (p (φ s))} (hx : PTime d x) :
    Method.Adapted (fun s => M (φ s)) d a₀ x := by
  let c := fun s => ¬Fits F i t u (φ s)
  let yes := fun s : Subtype c => φ s.1
  let no := fun s : {s // ¬c s} => φ s.1
  have Yd : PTree (sub d c) (fun s => e (yes s)) := hφ.pull Subtype.val PTree.self
  have Nd : PTree (sub d fun s => ¬c s) (fun s => e (no s)) := hφ.pull Subtype.val PTree.self
  choose L same gen using fun s : {s // ¬c s} => h.expand (no s) (not_not.mp s.2)
  have shape := Generated.shape_time gen hr hr' hu (hi.pull no Nd) (hp.pull no Nd)
    (hF.pull no Nd)
  refine ⟨c,((fits_time t u hi hF).pull φ hφ).not,⟨fun s => J (yes s),
    funext (fun s => h.direct (yes s) s.2),jd.params.pull yes Yd,jd.lengths.pull yes Yd,?_,?_⟩,
    ⟨L,funext same,shape,?_⟩⟩
  · exact jd.input.pull (fun s : Subtype c => ⟨yes s,x s.1⟩) (Yd.node hx.restrict)
  · exact jd.output.pull (fun v : Σ s : Subtype c, Str (J (yes s)).p.t => ⟨yes v.1,v.2⟩)
      (Yd.ext_map (fun s => Str (J s).p.t))
  · exact Generated.wire_time gen shape (hF.pull no Nd) (hp.pull no Nd)
      (x := fun s => x s.1) hx.restrict

end CompactFE.Topology
