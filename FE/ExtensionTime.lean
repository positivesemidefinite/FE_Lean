module
public import FE.GarbleTime
public import FE.LayoutEval
public import FE.IndexedDecode
public import FE.Extension
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Running an expanded job. All randomized publication, reassembly,
inner pad expansion and decoding are handled by uniform machines. -/
noncomputable section
namespace CompactFE.Dynamic.Extension
open Target Complexity Cryptography Machine Topology AnyInput ThreeXors.Paper
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2300000
variable {α : Type} {e : α → Complexity.Tree} {κ c₀ a₀ z : ℕ} {O : Obf κ c₀ a₀}
    {I Y : α → Type} {p : α → ℕ} {run : ∀ i, I i → Str (p i) → Y i}
    (E : ∀ i, Extension κ c₀ (run i))

abbrev Lines (i : α) := Idx (Message (E i).f (longSeed (E i).d))
abbrev Roots (i : α) := Root (Idx (TapeFor (E i).f (longSeed (E i).d))) (longSeed (E i).d)
structure ShapeTime (e : α → Complexity.Tree) (a₀ : ℕ) : Prop where
  size : PTime e (fun i => (E i).n)
  dimension : PTime e (fun i => (E i).d)
  gates : PTime e (fun i => (E i).f)
  params : PTime (ext e (Lines E)) fun u => ((E u.1).jobs u.2).p
  lengths : PTime (ext e (Lines E)) fun u => ((E u.1).jobs u.2).p.length a₀

def Descriptions (e : α → Complexity.Tree) (x : ∀ i, I i) :=
  PTime (ext (ext e (Roots E)) fun u => Lines E u.1) fun s =>
    ((E s.1.1).jobs s.2).compile.code (x s.1.1,x s.1.1,0,.inl s.1.2)

theorem issue_time (ho : ObfuscationWorks κ c₀ a₀ z O) (h : ShapeTime E e a₀)
    {x : ∀ i, I i} (hc : Descriptions E e x) :
    Sample e fun i => ((E i).print O).issue (x i) := by
  have K := Machine.long h.dimension
  exact layout_issue (fun i => (E i).layout) (fun i => (E i).jobs) ho
    (tape_space h.size h.gates K).idx (message_space h.size h.gates K).idx K h.params h.lengths
    (x := x) hc

theorem width_time (h : ShapeTime E e a₀) (O : Obf κ c₀ a₀) :
    PTime e (fun i => ((E i).print O).width) :=
  PTime.len (listing_space (fun i => (E i).layout) (fun i => (E i).jobs)
    (message_space h.size h.gates (Machine.long h.dimension)).idx h.lengths O).idx

variable [∀ i, Coded (Y i)]
structure WiringTime (e : α → Complexity.Tree) (x : ∀ i, Str (p i)) : Prop where
  sampler : ∀ i, (E i).draw.sampler = Interval.sampler (E i).pos
  position : PTime e (fun i => (E i).j)
  input : PTime (ext e (Lines E)) fun u => ((E u.1).jobs u.2).compile.input (x u.1)
  output : PTime (ext (ext e (Lines E)) fun u => Str ((E u.1).jobs u.2).p.t)
    fun s => ((E s.1.1).jobs s.1.2).compile.output s.2
  read : PTime (ext e fun i => Str (E i).f.1) fun s => (E s.1).read s.2

theorem eval_time (ho : ObfuscationWorks κ c₀ a₀ z O) (h : ShapeTime E e a₀)
    {x : ∀ i, Str (p i)} (u : WiringTime E e x)
    {w : ∀ i, Str ((E i).print O).width} (hw : PTime e w) :
    PTime e fun i => ((E i).print O).eval (w i) (x i) := by
  let T := fun i => Lines E i → F2
  have decode : PTime (ext e T) fun s => (E s.1).layout.decode s.2 :=
    indexed_decode (e := ext e T) (D := fun s => (E s.1).draw) (f := fun s => (E s.1).f)
      h.dimension.weaken (fun s => (E s.1).pos) (fun s => u.sampler s.1)
      h.size.weaken h.gates.weaken u.position.weaken PTime.var
  have out := layout_eval (fun i => (E i).layout) (fun i => (E i).jobs) ho
    (message_space h.size h.gates (Machine.long h.dimension)).idx h.params h.lengths
    hw (x := x) u.input u.output decode
  exact u.read.pull (fun i => ⟨i,((E i).layout.print ((E i).items O)).eval (w i) (x i)⟩)
    (PTree.self.node out)

end CompactFE.Dynamic.Extension
