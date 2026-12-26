module
public import FE.PuncturedPrograms
public import FE.TagLaw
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

def newReply (i : Index) {Q : ℕ} (W : ℕ) (g : Branches u sel i)
    (V : Bundle i.2 (k u sel i)) (tag : Str (b u i)) (ids : IDs Q i.1) : RepliesAt Q W :=
  fun a y =>
    let j := pickID ids a
    let f := readQuery i.2 y
    ((((D.family O).code i).replaced g V tag j f).bind (emit j f)).map (buffer W)

theorem newMatches (i : Index) {Q : ℕ} (W : ℕ) (g : Branches u sel i)
    (V : Bundle i.2 (k u sel i)) (tag : Str (b u i)) (ids : IDs Q i.1) :
    Matches (D.newReply O i W g V tag ids) (Fin.last Q)
      (fun a f => (((D.family O).code i).replaced g V tag (ids a) f).bind (emit (ids a) f)) := by
  intro a y f hy
  unfold newReply
  rw [pickID_eq,readQuery_eq hy]

theorem new_reply_time (h : D.Samplers) (printer : PPT (D.puncturedKey O)) (hp : PTime e p)
    (hq : PTime e q) (hw : PTime e w) (hx : PTime e x) (hv : PTime e v)
    (ht : PTime e t) (hj : PTime e J) :
    ReplyTime e fun i => D.newReply O (p i) (w i) (x i) (v i) (t i) (J i) := by
  let T := fun i => Fin (q i+1) × Str (w i)
  have hy : PTime (ext e T) (fun z => z.2) := PTime.var
  have a := pickID_time hq.weaken hp.fst.weaken hj.weaken hy.fst
  have f := readQuery_time hp.snd.weaken hw.weaken hy.snd
  have ans := D.replaced_time O h printer hp.weaken f a hx.weaken ht.weaken hv.weaken
  exact ans.map (Y := fun z => Str (w z.1)) (f := fun z => buffer (w z.1))
    (Parser.buffer_time hw.weaken.weaken PTime.var)

theorem newChallenge_time (hp : PTime e p) (hw : PTime e w) (hv : PTime e v)
    (ht : PTime e t) (hb : PTime e bit) :
    ChallengeTime e fun i y => buffer (w i) (t i,chooseRows (outer (v i)) (side (bit i) y)) := by
  have K := Machine.long (dims hp u sel).2
  have n := hp.snd
  apply Parser.buffer_time hw.weaken
  unfold chooseRows outer side
  ptime

theorem bundle_space (hp : PTime e p) (u : ℕ) (sel : Bool) :
    PSpace e fun i => Bundle (p i).2 (k u sel (p i)) :=
  .prod (.cube hp.snd) (.arrow (.fin hp.snd) (.arrow (.const F2) (.cube (Machine.long (dims hp u sel).2))))

theorem branch_space (hp : PTime e p) (u : ℕ) (sel : Bool) :
    PSpace e fun i => Branches u sel (p i) :=
  sibling_space ((PTime.const 2).mulNat (Machine.short (dims hp u sel).1))
    (Machine.long (dims hp u sel).2)

end CompactFE.Dynamic.Construction
