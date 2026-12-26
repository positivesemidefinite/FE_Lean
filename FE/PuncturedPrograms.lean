module
public import FE.PunctureTime
public import FE.EncWiring
public import FE.RandomTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The two punctured printer interfaces. All postprocessing of the
garbled literal and all GGM seed computations are accounted for here. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs AnyInput
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1500000
variable {κ c₀ a₀ u : ℕ} {sel : Bool}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)
abbrev Branches (u : ℕ) (sel : Bool) (i : Index) := Siblings (b u i) (k u sel i)
abbrev SheetInput (u : ℕ) (sel : Bool) (i : Index) := Literal i.2 (k u sel i) BitsOut
abbrev CutKeyInput (u : ℕ) (sel : Bool) (i : Index) :=
  Query i.2 × Str i.1 × Branches u sel i × Branches u sel i × SheetInput u sel i

def puncturedKey (i : Index) (x : CutKeyInput u sel i) :=
  ((D.family O).code i).punctureSecret x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
def puncturedPublic (i : Index) (x : PublicMatrix (shortDim u i) × Branches u sel i) :=
  ((D.family O).code i).puncturePublic x.1 x.2

variable {α : Type} {e : α → Complexity.Tree} {p : α → Index} {q w : α → ℕ}
    {f : ∀ i, Query (p i).2} {t : ∀ i, Str (b u (p i))}
    {j : ∀ i, Str (p i).1} {r : ∀ i, Str (k u sel (p i))}
    {x y : ∀ i, Branches u sel (p i)} {z : α → BitsOut}
    {v : ∀ i, Bundle (p i).2 (k u sel (p i))}

theorem answer_time (prt : PPT (D.puncturedKey O)) (hp : PTime e p)
    (hf : PTime e f) (hj : PTime e j) (hx : PTime e x) (hy : PTime e y)
    {g : ∀ i, SheetInput u sel (p i)} (hg : PTime e g) :
    Sample e (fun i => ((D.family O).code (p i)).answer (x i) (j i) (f i) (y i) (g i)) := by
  have P := (sample_iff.2 prt).pull (fun i => ⟨p i,f i,j i,x i,y i,g i⟩)
    (PTree.node hp (hf.pair (hj.pair (hx.pair (hy.pair hg)))))
  exact P.map (Y := fun i => Key (p i)) (f := fun i v => (f i,j i,v))
    (hf.weaken.pair (hj.weaken.pair PTime.var))

theorem garble_time (h : D.Samplers) (hp : PTime e p) (hf : PTime e f) (hz : PTime e z) :
    PTime e fun i => ((D.family O).code (p i)).garble (f i) (z i) :=
  encode_string (D := fun i => D.long (p i)) (dims hp u sel).2 (fun i => lp u sel (p i))
    (fun i => h.long (p i)) hp.snd hf hz

theorem after_time (h : D.Samplers) (prt : PPT (D.puncturedKey O)) (hp : PTime e p)
    (hf : PTime e f) (hj : PTime e j) (hx : PTime e x) (hy : PTime e y)
    (hv : PTime e v) (hz : PTime e z) :
    Sample e (fun i => ((D.family O).code (p i)).after (x i) (v i) (j i) (f i) (y i,z i)) := by
  have a := D.garble_time O h hp hf hz
  have W := wrap_time (D := fun i => D.long (p i)) (dims hp u sel).2
    (fun i => lp u sel (p i)) (fun i => h.long (p i)) hp.snd hp.fst hj hv a.snd
  exact D.answer_time O prt hp hf hj hx hy (a.fst.pair W)

theorem missing_time (h : D.Samplers) (hp : PTime e p) (hf : PTime e f) (ht : PTime e t) :
    Sample e (fun i => ((D.family O).code (p i)).missing (t i) (f i)) := by
  obtain ⟨S,L⟩ := dims hp u sel
  let T := fun i => Str (k u sel (p i))
  have K := Machine.long L
  have B := (PTime.const 2).mulNat (Machine.short S)
  have hd (i : Σ i, T i) := lp u sel (p i.1)
  have seed : PTime (ext e T) (fun z => z.2) := PTime.var
  have tree := doubles (e := ext e T) (D := fun z => D.long (p z.1))
    L.weaken hd (fun z => h.long _)
  have Y := cut_time K.weaken tree B.weaken seed ht.weaken
  have R := path_time (D := fun z : Σ i, T i => D.long (p z.1)) L.weaken hd
    (fun z => h.long _) seed B.weaken ht.weaken
  have A := tape_time (D := fun z : Σ i, T i => D.long (p z.1)) L.weaken hd
    (fun z => h.long _) hp.snd.weaken hf.weaken R
  have Z := store_time (tape_space hp.snd.weaken hf.weaken K.weaken) A
  let c := fun i => (D.family O).code (p i)
  exact ⟨_,fun i s => (cut (c i).G s (t i),leaf (c i).G ((c i).E (f i)) s (t i)),
    K,Y.pair Z,fun _ => rfl⟩

theorem replaced_time (h : D.Samplers) (prt : PPT (D.puncturedKey O)) (hp : PTime e p)
    (hf : PTime e f) (hj : PTime e j) (hx : PTime e x) (ht : PTime e t) (hv : PTime e v) :
    Sample e (fun i => (((D.family O).code (p i)).replaced (x i) (v i) (t i) (j i) (f i)).bind
      (emit (j i) (f i))) := by
  let T := fun i => Branches u sel (p i) × BitsOut
  have tape := D.missing_time O h hp hf ht
  have z : PTime (ext e T) (fun a => a.2) := PTime.var
  exact tape.bind (Y := fun i => Key (p i))
    (ν := fun i => ((D.family O).code (p i)).after (x i) (v i) (j i) (f i))
    (D.after_time O h prt hp.weaken hf.weaken hj.weaken hx.weaken z.fst hv.weaken z.snd)

end CompactFE.Dynamic.Construction
