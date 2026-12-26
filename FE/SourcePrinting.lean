module
public import FE.MethodTime
public import FE.AllControllers
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Applying the same compiler to ordinary and punctured data. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs AnyInput ThreeXors.Paper
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2300000
variable {κ c₀ a₀ u z : ℕ} {sel : Bool} {ρ : ℝ}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)

abbrev PublicData (u : ℕ) (sel : Bool) (i : Index) :=
  Small.SendData (PublicMatrix (shortDim u i)) (b u i) (k u sel i)
abbrev SecretData (u : ℕ) (sel : Bool) (i : Index) (f : Query i.2) :=
  Core.Data f (b u i) (k u sel i) i.1

structure CompilerTime (a₀ : ℕ) : Prop where
  sender : ∀ {α : Type} {e : α → Complexity.Tree} {p : α → Index}, PTime e p →
    ∀ x : ∀ i, PublicData u sel (p i), PTime e x →
      Method.Compiled (fun i => D.sender (p i)) e a₀ x
  reader : ∀ {α : Type} {e : α → Complexity.Tree} {p : α → Index}, PTime e p →
    ∀ f : ∀ i, Query (p i).2, PTime e f → ∀ x : ∀ i, SecretData u sel (p i) (f i), PTime e x →
      Method.Compiled (fun i => D.reader (p i) (f i)) e a₀ x
  publicWire : ∀ {α : Type} {e : α → Complexity.Tree} {p : α → Index}, PTime e p →
    ∀ x : ∀ i, Str (a u (p i)), PTime e x →
      Method.Adapted (fun i => D.sender (p i)) e a₀ x
  secretWire : ∀ {α : Type} {e : α → Complexity.Tree} {p : α → Index}, PTime e p →
    ∀ f : ∀ i, Query (p i).2, PTime e f → ∀ x : ∀ i, Str (b u (p i)), PTime e x →
      Method.Adapted (fun i => D.reader (p i) (f i)) e a₀ x


theorem serialize_time {α : Type} {e : α → Complexity.Tree} {w : α → ℕ}
    (h : PTime e w) : PTime (ext e fun i => Str (w i)) fun z => string z.2 := by
  have v : PTime (ext e fun i => Str (w i)) (fun z => z.2) := PTime.var
  exact PTime.ofFn h.weaken v.unlam

theorem source_printing (ho : ObfuscationWorks κ c₀ a₀ z O) (h : D.CompilerTime a₀) :
    D.Printing O := by
  constructor
  · let A := Σ i : Index, SenderInput u sel i
    have p : PTime enc (fun x : A => x.1) := PTree.self.fst
    have v : PTime enc (fun x : A => x.2) := PTree.self.snd
    have C := h.sender p (fun x => (x.2.1,.inl x.2.2)) (v.fst.pair v.snd.inl)
    exact sample_iff.1 (Method.issue_time _ ho C)
  · let A := Σ i : Index, ReceiverInput u sel i
    have p : PTime enc (fun x : A => x.1) := PTree.self.fst
    have v : PTime enc (fun x : A => x.2) := PTree.self.snd
    have C := h.reader p (fun x => x.2.1.2) v.fst.snd
      (fun x => (x.2.2.1,.inl (x.2.1.1,x.2.2.2))) (v.snd.fst.pair (v.fst.fst.pair v.snd.snd).inl)
    have W := Method.width_time _ O C
    have R := Method.issue_time _ ho C
    exact sample_iff.1 (R.map (Y := fun _ => BitsOut) (f := fun _ => string)
      (serialize_time W))
  · let A := Σ i : Index, PublicMatrix (shortDim u i) × Branches u sel i
    have p : PTime enc (fun x : A => x.1) := PTree.self.fst
    have v : PTime enc (fun x : A => x.2) := PTree.self.snd
    have C := h.sender p (fun x => (x.2.1,.inr x.2.2)) (v.fst.pair v.snd.inr)
    exact sample_iff.1 (Method.issue_time _ ho C)
  · let A := Σ i : Index, CutKeyInput u sel i
    have p : PTime enc (fun x : A => x.1) := PTree.self.fst
    have v : PTime enc (fun x : A => x.2) := PTree.self.snd
    have g := v.snd.snd.snd.snd
    have sp := sheet_space p.snd v.fst (Machine.long (dims p u sel).2)
    have G := (load_time sp g.fst).pair g.snd
    have C := h.reader p (fun x => x.2.1) v.fst
      (fun x => (x.2.2.1,.inr (x.2.2.2.1,x.2.2.2.2.1,Core.recover x.2.1 x.2.2.2.2.2)))
      (v.snd.fst.pair (v.snd.snd.fst.pair (v.snd.snd.snd.fst.pair G)).inr)
    have W := Method.width_time _ O C
    have R := Method.issue_time _ ho C
    exact sample_iff.1 (R.map (Y := fun _ => BitsOut) (f := fun _ => string)
      (serialize_time W))

end CompactFE.Dynamic.Construction
