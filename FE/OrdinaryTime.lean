module
public import FE.UniformFamilies
public import FE.MonitorTests
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Real key responses to a padded request. The index of the identifier
is the number of completed requests. The extra slot at zero budget and
the default parser output are never used on a genuine request. -/
noncomputable section
namespace CompactFE.Machine
open Target Complexity Cryptography Programs PairMachine
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
def readQuery (n : ℕ) {w : ℕ} (x : Str w) :=
  Parser.candidate n (Complexity.Tree.parse (List.ofFn fun i => decide (x i = 1))).fst

theorem readQuery_eq {w n : ℕ} {x : Str w} {f : Query n} (h : request x = some f) :
    readQuery n x = f := by
  rw [← Parser.read_request] at h
  unfold Parser.read at h
  dsimp only at h
  split at h
  · exact Option.some.inj h
  · contradiction

def pickID {q l : ℕ} (J : IDs q l) (a : Fin (q+1)) :=
  (List.ofFn J)[q-a.val]?.getD 0

theorem pickID_eq {q l : ℕ} (J : IDs q l) (i : Fin q) :
    pickID J ⟨(Fin.last q).val-i.val,by omega⟩ = J i := by
  have E : q-(q-i.val) = i.val := by omega
  simp [pickID,E,i.isLt]

variable {α : Type} {e : α → Complexity.Tree} {w n l q : α → ℕ}
theorem readQuery_time (hn : PTime e n) (hw : PTime e w) {x : ∀ i, Str (w i)}
    (hx : PTime e x) : PTime e (fun i => readQuery (n i) (x i)) := by
  have t : PTime e (fun i => List.ofFn fun j => decide (x i j = 1)) := by ptime
  exact Parser.candidate_time hn (PTree.parse t).fst

theorem pickID_time (hq : PTime e q) (hl : PTime e l) {J : ∀ i, IDs (q i) (l i)}
    (hJ : PTime e J) {a : ∀ i, Fin (q i+1)} (ha : PTime e a) :
    PTime e (fun i => pickID (J i) (a i)) := by
  unfold pickID
  ptime

end CompactFE.Machine

namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs PairMachine
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1400000
variable {κ c₀ a₀ u : ℕ} {sel : Bool}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)
variable {α : Type} {e : α → Complexity.Tree} {p : α → Index} {q w : α → ℕ}
    {r : ∀ i, Str (k u sel (p i))} {J : ∀ i, IDs (q i) (p i).1}

theorem ordinary_time (printer : PPT (D.printReader O)) (hp : PTime e p)
    (hr : PTime e r) {j : ∀ i, Str (p i).1} (hj : PTime e j)
    {f : ∀ i, Query (p i).2} (hf : PTime e f) :
    Sample e (fun i => ((D.family O).code (p i)).ordinary (r i) (j i) (f i)) := by
  let A := Σ i, Str (k u sel (p i))
  have hk := Machine.long (dims hp u sel).2
  have key := sample_iff.2 printer
  have draw : Sample (ext e fun i => Str (k u sel (p i))) (fun z =>
      D.printReader O (p z.1) ((r z.1,f z.1),j z.1,z.2)) :=
    key.pull (fun z : A => ⟨p z.1,(r z.1,f z.1),j z.1,z.2⟩)
      (PTree.node hp.weaken ((hr.pair hf).weaken.pair (hj.weaken.pair PTime.var)))
  have orig := Sample.given (Y := fun _ => BitsOut) hk
    (ν := fun i s => D.printReader O (p i) ((r i,f i),j i,s)) draw
  exact orig.map (Y := fun i => Key (p i)) (f := fun i v => (f i,j i,v))
    (hf.weaken.pair (hj.weaken.pair PTime.var))

def ordinaryReply (i : Index) {Q : ℕ} (W : ℕ) (s : Str (k u sel i))
    (ids : IDs Q i.1) : RepliesAt Q W :=
  fun a x => (((D.family O).code i).ordinary s (pickID ids a) (readQuery i.2 x)).map (buffer W)

theorem ordinary_matches (i : Index) {Q : ℕ} (W : ℕ) (s : Str (k u sel i)) (ids : IDs Q i.1) :
    Matches (D.ordinaryReply O i W s ids) (Fin.last Q)
      (fun a => ((D.family O).code i).ordinary s (ids a)) := by
  intro a x f hx
  unfold ordinaryReply
  rw [pickID_eq,readQuery_eq hx]

theorem ordinary_reply_time (printer : PPT (D.printReader O)) (hp : PTime e p)
    (hq : PTime e q) (hw : PTime e w) (hr : PTime e r) (hj : PTime e J) :
    ReplyTime e fun i => D.ordinaryReply O (p i) (w i) (r i) (J i) := by
  let T := fun i => Fin (q i+1) × Str (w i)
  have ht : PTime (ext e T) (fun z => z.2) := PTime.var
  have a := pickID_time hq.weaken hp.fst.weaken hj.weaken ht.fst
  have f := readQuery_time hp.snd.weaken hw.weaken ht.snd
  have ans := D.ordinary_time O printer hp.weaken hr.weaken a f
  exact ans.map (Y := fun z => Str (w z.1)) (f := fun z => buffer (w z.1))
    (Parser.buffer_time hw.weaken.weaken PTime.var)

end CompactFE.Dynamic.Construction
