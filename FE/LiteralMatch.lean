module
public import FE.LiteralReplies
@[expose] public section
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs PairMachine MonitorMachine Concrete Filter
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1750000
variable {κ c₀ a₀ u : ℕ} {sel : Bool} {ρ : ℝ}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)
variable {α : Type} {e : α → Complexity.Tree} {p : α → Index} {q w : α → ℕ}
    {x : ∀ i, Branches u sel (p i)} {J : ∀ i, IDs (q i) (p i).1}
    {t : ∀ i, Str (b u (p i))} {m : ∀ i, PublicMatrix (shortDim u (p i))}
    {v : ∀ i, Bundle (p i).2 (k u sel (p i))}
    {step : ∀ i, Step (p i).2 (w i)} {bit : α → Bool}
open AnyInput Dialogue Local
variable {j : ∀ i, Str (p i).1} {f : ∀ i, Query (p i).2}
    {y r : ∀ i, Chosen u sel (p i)} {a : ∀ i, Str (p i).2}
    {z : ∀ i, Selected u sel (p i)} {g : ∀ i, SheetInput u sel (p i)}
    {pair : ∀ i, Pair (p i).2} {pad : ∀ i, Pads (p i).2 (k u sel (p i)) (q i)}

def pickPad {n k q : ℕ} (P : Pads n k q) (c : Fin (q+1)) : Active n k :=
  fun i => (List.ofFn (P i))[q-c.val]?.getD 0

theorem pickPad_eq {n k q : ℕ} (P : Pads n k q) (i : Fin q) :
    pickPad P ⟨(Fin.last q).val-i.val,by omega⟩ = transpose P i := by
  have E : q-(q-i.val) = i.val := by omega
  funext b
  simp [pickPad,E,i.isLt,transpose]

theorem pickPad_time (hp : PTime e p) (hq : PTime e q) (hpad : PTime e pad)
    {c : ∀ i, Fin (q i+1)} (hc : PTime e c) :
    PTime e fun i => pickPad (pad i) (c i) := by
  have N := hp.snd
  have K := Machine.long (dims hp u sel).2
  unfold pickPad
  polytime

def tableReply (i : Index) {Q : ℕ} (W : ℕ) (g : Branches u sel i)
    (t : Str (b u i)) (y : Chosen u sel i) (a : Str i.2) (ids : IDs Q i.1) : RepliesAt Q W :=
  fun c u => (D.tableOne O i g t y a (pickID ids c) (readQuery i.2 u)).map (buffer W)

theorem tableMatches (i : Index) {Q : ℕ} (W : ℕ) (g : Branches u sel i)
    (t : Str (b u i)) (y : Chosen u sel i) (a : Str i.2) (ids : IDs Q i.1) :
    Matches (D.tableReply O i W g t y a ids) (Fin.last Q)
      (fun c => D.tableOne O i g t y a (ids c)) := by
  intro c u f hu
  unfold tableReply
  rw [pickID_eq,readQuery_eq hu]

theorem table_reply_time (h : D.Samplers) (printer : PPT (D.puncturedKey O)) (hp : PTime e p)
    (hq : PTime e q) (hw : PTime e w) (hx : PTime e x) (ht : PTime e t)
    (hy : PTime e y) (ha : PTime e a) (hj : PTime e J) :
    ReplyTime e fun i => D.tableReply O (p i) (w i) (x i) (t i) (y i) (a i) (J i) := by
  let T := fun i => Fin (q i+1) × Str (w i)
  have hu : PTime (ext e T) (fun z => z.2) := PTime.var
  have j := pickID_time hq.weaken hp.fst.weaken hj.weaken hu.fst
  have f := readQuery_time hp.snd.weaken hw.weaken hu.snd
  have ans := D.table_time O h printer hp.weaken f j hx.weaken ht.weaken hy.weaken ha.weaken
  exact ans.map (Y := fun z => Str (w z.1)) (f := fun z => buffer (w z.1))
    (Parser.buffer_time hw.weaken.weaken PTime.var)

def maskReply (i : Index) {Q : ℕ} (W : ℕ) (g : Branches u sel i)
    (t : Str (b u i)) (y : Chosen u sel i) (a : Str i.2) (ids : IDs Q i.1) (P : Pads i.2 (k u sel i) Q) : RepliesAt Q W :=
  fun c u => (D.maskOne O i g t y a (pickID ids c) (pickPad P c) (readQuery i.2 u)).map (buffer W)

theorem maskMatches (i : Index) {Q : ℕ} (W : ℕ) (g : Branches u sel i)
    (t : Str (b u i)) (y : Chosen u sel i) (a : Str i.2) (ids : IDs Q i.1) (P : Pads i.2 (k u sel i) Q) :
    Matches (D.maskReply O i W g t y a ids P) (Fin.last Q)
      (fun c => D.maskOne O i g t y a (ids c) (transpose P c)) := by
  intro c u f hu
  unfold maskReply
  rw [pickID_eq,pickPad_eq,readQuery_eq hu]

theorem mask_reply_time (h : D.Samplers) (printer : PPT (D.puncturedKey O)) (hp : PTime e p)
    (hq : PTime e q) (hw : PTime e w) (hx : PTime e x) (ht : PTime e t)
    (hy : PTime e y) (ha : PTime e a) (hj : PTime e J) (hpad : PTime e pad) :
    ReplyTime e fun i => D.maskReply O (p i) (w i) (x i) (t i) (y i) (a i) (J i) (pad i) := by
  let T := fun i => Fin (q i+1) × Str (w i)
  have hu : PTime (ext e T) (fun z => z.2) := PTime.var
  have j := pickID_time hq.weaken hp.fst.weaken hj.weaken hu.fst
  have f := readQuery_time hp.snd.weaken hw.weaken hu.snd
  have ans := D.mask_one_time O h printer hp.weaken f j hx.weaken ht.weaken hy.weaken ha.weaken
    (pickPad_time hp.weaken hq.weaken hpad.weaken hu.fst)
  exact ans.map (Y := fun z => Str (w z.1)) (f := fun z => buffer (w z.1))
    (Parser.buffer_time hw.weaken.weaken PTime.var)


end CompactFE.Dynamic.Construction
