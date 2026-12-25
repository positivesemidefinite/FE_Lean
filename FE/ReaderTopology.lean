module
public import FE.SenderTopology
@[expose] public section


/-! Generating the circuit-specific topology for both fillings of the
reader. The encoded query is supplied to the compiler. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs AnyInput Topology
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2300000
variable {κ c₀ u : ℕ} {sel : Bool} (D : Construction κ c₀ u sel)
variable {α : Type} {e : α → Complexity.Tree} {p : α → Index}

abbrev Body (u : ℕ) (sel : Bool) (i : Index) (f : Query i.2) :=
  Core.Payload f (k u sel i)
abbrev SecretWires (u : ℕ) (sel : Bool) (i : Index) (f : Query i.2) :=
  Inputs (Str i.1) (Str (k u sel i) × Str (k u sel i))
    (Branches u sel i × Branches u sel i × Body u sel i f) (b u i)

def fillSecret (u : ℕ) (sel : Bool) (i : Index) (f : Query i.2) :
    SecretData u sel i f → Str (b u i) → SecretWires u sel i f
  | (j,.inl r) => fun z => (1,j,r,0,z)
  | (j,.inr g) => fun z => (0,j,0,g,z)

def runSecret (i : Index) (f : Query i.2) (v : SecretWires u sel i f) : Body u sel i f :=
  if v.1 = 1 then (D.core i).reader f (v.2.1,.inl v.2.2.1) v.2.2.2.2
  else (D.core i).reader f (v.2.1,.inr v.2.2.2.1) v.2.2.2.2

variable {f : ∀ i, Query (p i).2}

theorem body_space (hp : PTime e p) (hf : PTime e f) (u : ℕ) (sel : Bool) :
    PSpace e fun i => Body u sel (p i) (f i) := by
  have K := Machine.long (dims hp u sel).2
  exact .prod (sheet_space hp.snd hf K)
    (.arrow (.fin hp.snd) (.arrow (.const F2) (.prod (.const F2) (.cube K))))

theorem body_time (h : D.Samplers) (hp : PTime e p) (hf : PTime e f)
    {j : ∀ i, Str (p i).1} (hj : PTime e j)
    {r s : ∀ i, Str (k u sel (p i))} (hr : PTime e r) (hs : PTime e s) :
    PTime e fun i =>
      let C := D.core (p i)
      let g := C.gc (f i) (s i)
      (g.1,wrap C.mask (j i) (C.R (r i)) g.2) := by
  have L := (dims hp u sel).2
  have R := produce_time (D := fun i => D.long (p i)) L (fun i => lp u sel _)
    (fun i => h.long _) (bundle_space hp u sel) hr
  have T := tape_time (D := fun i => D.long (p i)) L (fun i => lp u sel _)
    (fun i => h.long _) hp.snd hf hs
  have G := encode_sheet (D := fun i => D.long (p i)) L (fun i => lp u sel _)
    (fun i => h.long _) hp.snd hf T
  have W := wrap_time (D := fun i => D.long (p i)) L (fun i => lp u sel _)
    (fun i => h.long _) hp.snd hp.fst hj R G.snd
  exact G.fst.pair W

theorem secret_eval_time (h : D.Samplers) (hp : PTime e p) (hf : PTime e f)
    {v : ∀ i, SecretWires u sel (p i) (f i)} (hv : PTime e v) :
    PTime e fun i => D.runSecret (p i) (f i) (v i) := by
  obtain ⟨S,L⟩ := dims hp u sel
  have K := Machine.long L
  have B := (PTime.const 2).mulNat (Machine.short S)
  have T := hv.snd.snd.snd.snd
  have j := hv.snd.fst
  have x := hv.snd.snd.fst
  have y := hv.snd.snd.snd.fst
  have G := doubles (D := fun i => D.long (p i)) L (fun i => lp u sel _) (fun i => h.long _)
  have A := path_time (D := fun i => D.long (p i)) L (fun i => lp u sel _) (fun i => h.long _)
    x.fst B T
  have C := path_time (D := fun i => D.long (p i)) L (fun i => lp u sel _) (fun i => h.long _)
    x.snd B T
  have R := punctured_time K G B y.fst T
  have Q := punctured_time K G B y.snd.fst T
  refine PTime.congr (PTime.ite (PDec.eq hv.fst (.const 1)) (D.body_time h hp hf j A C)
    (PTime.ite (PDec.eq T (PTime.app _ _ y.fst.fst (.const 0))) y.snd.snd
      (D.body_time h hp hf j R Q))) ?_
  intro i
  simp only [runSecret,Core.reader,cutRead]
  split
  · rfl
  · by_cases eq : (v i).2.2.2.2 = (v i).2.2.2.1.1.1 0
    · simp only [if_pos eq]; split <;> first | rfl | contradiction
    · simp only [if_neg eq]; split <;> first | rfl | contradiction


theorem reader_topology (h : D.Samplers) (hp : PTime e p) (hf : PTime e f) :
    Generates e (fun i => (D.core (p i)).reader (f i)) (fun i => fillSecret u sel (p i) (f i)) := by
  obtain ⟨S,L⟩ := dims hp u sel
  have Y := body_space hp hf u sel
  have K := PSpace.cube (Machine.long L)
  have B := branch_space hp u sel
  have X : PSpace e fun i => SecretWires u sel (p i) (f i) :=
    .prod (.const F2) (.prod (.cube hp.fst) (.prod (.prod K K)
      (.prod (.prod B (.prod B Y)) (.cube ((PTime.const 2).mulNat (Machine.short S))))))
  refine filled_topology X Y _ ?_ (fun i => D.runSecret (p i) (f i))
    (D.secret_eval_time h hp.weaken hf.weaken PTime.var) ?_
  · rintro i ⟨m,r|g⟩ <;> simp only [fillSecret] <;> fun_prop
  · rintro i ⟨m,r|g⟩ z <;> simp [fillSecret,runSecret]

end CompactFE.Dynamic.Construction
