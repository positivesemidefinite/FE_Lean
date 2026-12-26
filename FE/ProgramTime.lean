module
public import FE.EncryptTime
public import FE.KeyTime
public import FE.CompactFamilies
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The two probabilistic algorithms use only the ordinary (unpunctured)
print jobs. The input of a reader includes its full circuit description. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1500000
variable {κ c₀ a₀ u : ℕ} {sel : Bool}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)

def printPublic (i : Index) (x : SenderInput u sel i) :=
  (D.publicJob O i).issue (x.1,.inl x.2)
def printReader (i : Index) (x : ReceiverInput u sel i) :=
  ((D.keyJob O i x.1.2).issue (x.2.1,.inl (x.1.1,x.2.2))).map string

theorem setup_uniform (h : PPT (D.printPublic O)) :
    Samplable (fun i => ((D.family O).code i).scheme.setup) :=
  setup_time (u := u) (sel := sel) (w := (D.family O).width) (D.printPublic O) h

theorem issue_uniform (h : PPT (D.printReader O)) :
    PPT (fun i (z : Str (k u sel i) × Query i.2) => ((D.family O).code i).scheme.keygen z.1 z.2) :=
  issue_time (u := u) (sel := sel) (D.printReader O) h

theorem tag_uniform (h : D.Samplers) :
    Efficient (fun (i : Index) (x : PublicMatrix (shortDim u i) × Str (a u i)) =>
      ((D.family O).code i).tag x.1 x.2) := by
  let A := Σ i : Index, PublicMatrix (shortDim u i) × Str (a u i)
  have p : PTime enc (fun x : A => x.1) := PTree.self.fst
  have z : PTime enc (fun x : A => x.2) := PTree.self.snd
  exact (draw_tag (D := fun x : A => D.short x.1) (dims p u sel).1
    (fun x => sp u x.1) (fun x => h.short x.1) z).polyTime

end CompactFE.Dynamic.Construction
