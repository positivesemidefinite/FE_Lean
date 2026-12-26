module
public import FE.RandomTime
public import FE.EncWiring
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Uniform setup and issuance from uniform public and secret printers.
The randomness of the matrix, the master seed, the identifier and the
per-key seed is independent of every draw used inside the printers. -/
noncomputable section
namespace CompactFE.Machine
open Complexity Target Cryptography Stretch Dynamic
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1500000

theorem Sample.matrix {α : Type} {e : α → Complexity.Tree} {d : α → ℕ} (h : PTime e d) :
    Sample e (fun i => unif (PublicMatrix (d i))) := by
  refine ⟨_,fun i r => (start (d i) r).1,long h,(start_time h.weaken PTime.var).fst,fun i => ?_⟩
  exact ((law_comp (start_uniform (d i)) Prod.fst).trans (law_fst id)).symm

variable {u : ℕ} {sel : Bool} {w : Index → ℕ}
abbrev SenderInput (u : ℕ) (sel : Bool) (i : Index) :=
  PublicMatrix (shortDim u i) × Str (k u sel i)
abbrev ReceiverInput (u : ℕ) (sel : Bool) (i : Index) :=
  (Str (k u sel i) × Query i.2) × Str i.1 × Str (k u sel i)

theorem setup_generic {M Z : Index → Type} [∀ i, Coded (M i)] [∀ i, Coded (Z i)]
    [∀ i, Finite (M i)] [∀ i, Nonempty (M i)] {q : Index → ℕ}
    (s : Sample enc fun i => unif (M i)) (l : PTime enc q)
    (F : ∀ i, M i × Str (q i) → Law (Z i)) (h : PPT F) :
    Samplable (fun i => (unif (M i)).bind fun m =>
      (unif (Str (q i))).bind fun r => (F i (m,r)).map fun z => ((m,z),r)) := by
  let K := fun i : Index => Str (q i)
  let Y := fun i : Index => (M i × Z i) × K i
  have ht := sample_iff.2 h
  let A := Σ i : Index, M i
  let B := Σ p : A, K p.1
  let E := ext (ext enc M) fun p => K p.1
  have draw : Sample E (fun p : B => F p.1.1 (p.1.2,p.2)) :=
    ht.pull (fun p : B => ⟨p.1.1,p.1.2,p.2⟩)
      (PTree.self.fst.fst.node (PTree.self.fst.snd.node PTree.self.snd))
  apply sample_iff.1
  refine Sample.bind (Y := Y) s
    (ν := fun i m => (unif (K i)).bind fun r => (F i (m,r)).map fun z => ((m,z),r)) ?_
  refine Sample.given (Y := fun p : A => Y p.1) l.weaken
    (ν := fun p r => (F p.1 (p.2,r)).map fun z => ((p.2,z),r)) ?_
  refine draw.map (Y := fun p => Y p.1.1) (f := fun p z => ((p.1.2,z),p.2)) ?_
  exact (PTree.self.fst.fst.snd.node PTree.self.snd).node PTree.self.fst.snd

theorem setup_time (F : ∀ i, SenderInput u sel i → Law (Str (w i))) (h : PPT F) :
    Samplable (fun i => (unif (PublicMatrix (shortDim u i))).bind fun m =>
      (unif (Str (k u sel i))).bind fun r => (F i (m,r)).map fun z => ((m,z),r)) := by
  have idt : PTime enc (fun i : Index => i) := PTree.self
  obtain ⟨s,l⟩ := dims idt u sel
  exact setup_generic (M := fun i => PublicMatrix (shortDim u i)) (Z := fun i => Str (w i))
    (q := k u sel) (Sample.matrix s) (long l) F h

theorem issue_time (F : ∀ i, ReceiverInput u sel i → Law BitsOut) (h : PPT F) :
    PPT (fun i : Index => fun z : Str (k u sel i) × Query i.2 =>
      (unif (Str i.1)).bind fun j => (unif (Str (k u sel i))).bind fun s =>
        (F i (z,j,s)).map fun v => (z.2,j,v)) := by
  let A := Σ i : Index, Str (k u sel i) × Query i.2
  let B := Σ p : A, Str p.1.1
  let C := Σ p : B, Str (k u sel p.1.1)
  let E := ext (ext enc fun p : A => Str p.1.1) fun p => Str (k u sel p.1.1)
  have ht := sample_iff.2 h
  have ip : PTime enc (fun p : A => p.1) := PTree.self.fst
  have K := long (dims ip u sel).2
  have draw : Sample E (fun p : C => F p.1.1.1 (p.1.1.2,p.1.2,p.2)) :=
    ht.pull (fun p : C => ⟨p.1.1.1,p.1.1.2,p.1.2,p.2⟩)
      (PTree.self.fst.fst.fst.node (PTree.self.fst.fst.snd.node
        (PTree.self.fst.snd.node PTree.self.snd)))
  apply sample_iff.1
  refine Sample.given (Y := fun p : A => Key p.1) ip.fst
    (ν := fun p j => (unif (Str (k u sel p.1))).bind fun s =>
       (F p.1 (p.2,j,s)).map fun v => (p.2.2,j,v)) ?_
  refine Sample.given (Y := fun p : B => Key p.1.1) K.weaken
    (ν := fun p s => (F p.1.1 (p.1.2,p.2,s)).map fun v => (p.1.2.2,p.2,v)) ?_
  refine draw.map (Y := fun p => Key p.1.1.1) (f := fun p v => (p.1.1.2.2,p.1.2,v)) ?_
  exact PTree.self.fst.fst.fst.snd.snd.node (PTree.self.fst.fst.snd.node PTree.self.snd)

end CompactFE.Machine
