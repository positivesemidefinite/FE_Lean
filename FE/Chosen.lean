module
public import FE.ChoicePair
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! In selective mode the public seed computation is indexed by the
security parameter alone. The n encryptions of individual bits take
place after this computation. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs AnyInput Topology ThreeXors.Paper Filter Shared
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {κ c₀ a₀ z u t : ℕ} {sel : Bool} {ρ : ℝ} {O : Obf κ c₀ a₀}
variable {G : Topology.Generator u} {α : Type} {e : α → Complexity.Tree} {p : α → Index}


def publicIndex (sel : Bool) (i : Index) : Index := (i.1,if sel then 0 else i.2)
def publicView (sel : Bool) (i : Index) := enc (publicIndex sel i)

theorem publicSize (sel : Bool) (i : Index) :
    (publicView sel i).size + 1 ≤ (size sel i + 2)^2 := by
  change (Complexity.Tree.node (enc i.1) (enc (if sel then (0 : ℕ) else i.2))).size + 1 ≤ _
  cases sel <;> simp only [Complexity.Tree.size,size,size_enc_nat,Bool.false_eq_true,if_false,if_true] <;> nlinarith

theorem publicView_time (sel : Bool) (hp : PTime e p) :
    PTree e (fun s => publicView sel (p s)) := by
  cases sel
  · exact hp
  · exact hp.fst.pair (.const (0:ℕ))

structure UniformChoice (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀) : Prop where
  samplers : D.Samplers
  sender : Topology.Choice (publicView sel) O u (publicIndex sel) D.sender
  reader : Topology.Choice enc O u (fun s : Request => s.1) (fun s => D.reader s.1 s.2)

theorem uniform_choice (s : Setting κ c₀) (sel : Bool) (above : Above G O t)
    (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) :
    ∃ D : Construction κ c₀ u sel, D.UniformChoice O := by
  have P : PTime (publicView sel) (publicIndex sel) := PTree.self
  obtain ⟨M,hm⟩ := sender_choice s sel above hr hr' hu P
  have I : PTime enc (fun x : Request => x.1) := PTree.self.fst
  have F : PTime enc (fun x : Request => x.2) := PTree.self.snd
  obtain ⟨K,hk⟩ := reader_choice s sel above hr hr' hu I F
  cases sel <;> exact ⟨⟨shortDraw u,longDraw u _,M,fun i f => K ⟨i,f⟩⟩,
    ⟨fun _ => rfl,fun _ => rfl⟩,hm,hk⟩

variable {D : Construction κ c₀ u sel}
theorem UniformChoice.compiler (H : D.UniformChoice O) : D.CompilerTime a₀ := by
  constructor
  · intro α e p hp x hx
    exact H.sender.compiled p (publicView_time sel hp) x hx
  · intro α e p hp f hf x hx
    exact H.reader.compiled (fun s => ⟨p s,f s⟩) (hp.node hf) x hx
  · intro α e p hp x hx
    exact H.sender.adapted p (publicView_time sel hp) x hx
  · intro α e p hp f hf x hx
    exact H.reader.adapted (fun s => ⟨p s,f s⟩) (hp.node hf) x hx

theorem UniformChoice.scales (H : D.UniformChoice O) : D.Scales :=
  ⟨H.sender.scale,fun i f => H.reader.scale ⟨i,f⟩⟩

end CompactFE.Dynamic.Construction
