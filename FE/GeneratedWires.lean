module
public import FE.GeneratedTime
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
variable [∀ s, Coded (Y s)] [∀ s, Bits (Y s)]

theorem Generated.shape_time (H : ∀ s, Generated G O (a u (i s)) (E s) (F s))
    (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ)
    (hi : PTime e i) (hp : PTime e p) (hF : PublicTopology e F) :
    Extension.ShapeTime E e a₀ :=
  Extension.shape_time E hr hr' hu hi hp (fun s => (H s).size) a₀
    (hF.1.congr fun s => (H s).size.shape) (PTree.congr hF.2.1 fun s => (H s).gates)

theorem Generated.wire_time (H : ∀ s, Generated G O (a u (i s)) (E s) (F s))
    (hs : Extension.ShapeTime E e a₀) (hF : PublicTopology e F) (hp : PTime e p)
    {x : ∀ s, Str (p s)} (hx : PTime e x) :
    Extension.WiringTime E e x := by
  let W := Extension.Lines E
  let J := fun z : Σ s, W s => (E z.1).jobs z.2
  choose hI aI using fun z : Σ s, W s => ((H z.1).ports z.2).1
  choose hO aO using fun z : Σ s, W s => ((H z.1).ports z.2).2
  have P : PTime (ext e W) (fun z => (J z).p.l) := PTree.snd (PTree.snd (PTree.snd hs.params)) |>.fst
  refine ⟨fun s => (H s).size.sampler,Generated.position H,?_,?_,?_⟩
  · exact (write_time (PSpace.cube hp.weaken) P hI hx.weaken).congr (fun z => congrFun (aI z) _)
  · let Q := fun z : Σ s, W s => Str (J z).p.t
    have V : PTime (ext (ext e W) Q) (fun z => z.2) := PTime.var
    exact (read_time (.const F2) (fun z => hO z.1) V).congr (fun z => congrFun (aO z.1) _)
  · let R := fun s => Str (E s).f.1
    let A := Σ s, R s
    choose t z eq using fun y : A => (H y.1).read y.2
    have V : PTime (ext e R) t := PTree.congr (PTree.self.snd (e := ext e R)) fun y => (z y).symm
    exact (hF.2.2.2.pull (fun y : A => ⟨y.1,t y⟩) (PTree.self.fst.node V)).congr eq

theorem PublicTopology.pull {β : Type} {d : β → Complexity.Tree} (h : PublicTopology e F)
    (φ : β → α) (hφ : PTree d fun s => e (φ s)) : PublicTopology d (fun s => F (φ s)) :=
  ⟨h.1.pull φ hφ,h.2.1.pull φ hφ,fun s => h.2.2.1 _,
    h.2.2.2.pull (fun u : Σ s, Str (F (φ s)).f.1 => ⟨φ u.1,u.2⟩) (hφ.ext_map (fun s => Str (F s).f.1))⟩

end CompactFE.Topology
