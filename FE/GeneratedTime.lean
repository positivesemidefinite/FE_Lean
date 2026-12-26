module
public import FE.Generated
public import FE.ShapeTime
public import FE.UniformTopology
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

theorem length_time {n : α → ℕ} {f : ∀ s, Query (n s)} {k : α → ℕ}
    (hn : PTime e n) (hf : PTime e f) (hk : PTime e k) :
    PTime e fun s => Local.length (k s) (GC.Nodes (n s+2) (f s).1 (f s).2.1) := by
  have P : PSpace e fun s => Pke.Garble.Pads (k s) (GC.Nodes (n s+2) (f s).1 (f s).2.1) :=
    .arrow (.prod (.prod (nodes hn hf) (.const (F2 × F2))) (.const F2))
      (.prod (.const F2) (.cube hk))
  exact (PTime.const 2).clog (PTime.len P.idx)

theorem Generated.position (H : ∀ s, Generated G O (a u (i s)) (E s) (F s)) :
    PTime e fun s => (E s).j :=
  PTime.finMk ((PTime.const 0).congr (fun s => (H s).first))

theorem Generated.code_time (H : ∀ s, Generated G O (a u (i s)) (E s) (F s))
    (hs : Extension.ShapeTime E e a₀) (hp : PTime e p) (hi : PTime e i)
    {x : ∀ s, I s}
    (hx : PTime (ext e fun s => Str (p s)) fun z => (F z.1).input (x z.1) z.2) :
    Extension.Descriptions E e x := by
  let R := Extension.Roots E
  let W := Extension.Lines E
  let Z := Σ r : Σ s, R s, W r.1
  let base := ext (ext e R) fun r => W r.1
  have fill : PTime (ext e fun s => Str (p s)) fun z => (E z.1).input (x z.1) z.2 :=
    PTree.congr hx fun z => (H z.1).fill _ _
  have K := Machine.long hs.dimension
  have A := Local.port_time hp hs.size (fun s => (H s).proj (x s)) fill
  have J : PTime e (fun s => (E s).j) := Generated.position H
  have L := length_time hs.size hs.gates K
  have B := (PTime.const 2).mulNat (Machine.short (dims hi u false).1)
  have V : PTime base (fun q : Z => q.1.2) := PTree.self.fst.snd
  have U : PTime base (fun q : Z => q.2) := PTime.var
  have P := Local.piece_time (e := base) (f := fun q => (E q.1.1).f)
    hs.size.weaken.weaken hs.gates.weaken.weaken K.weaken.weaken A.weaken.weaken V U
  choose t view printed using fun z : Z => (H z.1.1).printed z.2 (x z.1.1) z.1.2
  have a : PTree base (fun q : Z => (t q).view) :=
    PTree.congr (B.weaken.weaken.pair (hp.weaken.weaken.pair
      (L.weaken.weaken.pair (J.weaken.weaken.pair P)))) (fun q => view q)
  exact PTree.congr (G.fast.pull t a) printed

end CompactFE.Topology
