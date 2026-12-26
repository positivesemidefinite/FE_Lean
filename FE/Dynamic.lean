module
public import FE.OrderedStorage
public import FE.Unbounded
public import FE.AnyInput
public import FE.Target
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A single public setup for all circuit sizes. A request determines
its own garbling space and the size of its published program.
Fixed-width data are serialized only at the external interface. -/
noncomputable section
namespace CompactFE.Dynamic
open Complexity Cryptography AnyInput Target Programs Local
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 2600000
variable {n a b k l w S : ℕ} {M I X Y : Type}

def string (v : Str w) : BitsOut := List.ofFn v
def unstring (w : ℕ) (s : BitsOut) : Str w := fun i => s[i.val]?.getD 0
@[simp] theorem unstring_string (v : Str w) : unstring w (string v) = v := by
  funext i
  simp [unstring,string]

structure Printed (run : I → X → Y) where
  width : ℕ
  issue : I → Law (Str width)
  eval : Str width → X → Y

variable {run : I → X → Y}
def Printed.Correct (L : Printed run) (η : ℝ) :=
  ∀ i, (L.issue i).pr (fun z => ¬∀ x, L.eval z x = run i x) ≤ η
def Printed.Private (L : Printed run) (S : ℕ) (ε : ℝ) :=
  ∀ i j, run i = run j → Indist S ε (L.issue i) (L.issue j)

structure Core (n a b k l : ℕ) (M : Type) where
  maps : Law M
  tag : M → Str a → Str b
  G : Str k → Str k × Str k
  R : Str k → Bundle n k
  out : Str k → Lbl k
  tape : ∀ f : Query n, StreamFor f k
  pad : ∀ f : Query n, PadFor f k

namespace Core
variable (C : Core n a b k l M)

def mask : Mask k l := leaf C.G C.out

def sender : Small.SendData M b k → Str a → Rows n k
 | (m,.inl r) => fun σ => outer (leaf C.G C.R r (C.tag m σ))
 | (m,.inr p) => cutSend C.G C.R (C.tag m) p

abbrev Payload (f : Query n) (k : ℕ) := Literal n k (SheetFor f k)
abbrev Data (f : Query n) (b k l : ℕ) :=
  Str l × ((Str k × Str k) ⊕ (Siblings b k × Siblings b k × Payload f k))

def gc (f : Query n) (r : Str k) := AnyInput.encode f (C.pad f) (C.tape f r)
def reader (f : Query n) : Data f b k l → Str b → Payload f k
 | (j,.inl (r,s)) => fullRead C.G C.R C.mask (fun _ : Unit => C.gc f) () j r s
 | (j,.inr (p,q,z)) => cutRead C.G C.R C.mask (fun _ : Unit => C.gc f) () j p q z

variable (P : Printed C.sender) (K : ∀ f, Printed (C.reader f))

def save (f : Query n) (g : Payload f k) : Literal n k BitsOut := (store g.1,g.2)
def recover (f : Query n) (g : Literal n k BitsOut) : Payload f k :=
  (load (SheetFor f k) g.1,g.2)
@[simp] theorem recover_save (f : Query n) (g : Payload f k) : recover f (save f g) = g := by
  simp [recover,save]

def code : Programs n a b k l (Query n) Answer M BitsOut BitsOut (Str P.width) BitsOut where
  eval := queryEval
  maps := C.maps
  tag := C.tag
  G := C.G
  R := C.R
  E f r := store (C.tape f r)
  P := C.mask
  garble f z := save f (AnyInput.encode f (C.pad f) (load (TapeFor f k) z))
  decode f z v := ⟨f.1,AnyInput.decode f (C.pad f) (load (SheetFor f k) z) v⟩
  fullPublic m r := P.issue (m,.inl r)
  secret f j r s := ((K f).issue (j,.inl (r,s))).map string
  sendEval := P.eval
  readEval f z u := save f ((K f).eval (unstring _ z) u)
  puncturePublic m p := P.issue (m,.inr p)
  punctureSecret f j p q z := ((K f).issue (j,.inr (p,q,recover f z))).map string

def tests (S N : ℕ) : Variable n a b k l (Query n) Answer M BitsOut BitsOut (Str P.width) BitsOut where
  toPrograms := C.code P K
  random f := law (store (X := TapeFor f k))
  readTests f h := querySize f ≤ N ∧ Testable S (fun z : Str (K f).width => h (string z))
  tapeTests f h := querySize f ≤ N ∧ Testable S (fun z : Siblings b k × TapeFor f k => h (z.1,store z.2))
  tableTests f h := querySize f ≤ N ∧ Testable S (fun z : SheetFor f k × Active n k => h (store z.1,z.2))

theorem gc_correct : (C.code P K).scheme.GarblingCorrect := by
  intro f s t x
  simp only [code,Programs.scheme,leaf,save,load_store,queryEval,AnyInput.correct]

theorem read_encoded (f : Query n) (j : Str l) (r s : Str k) (t : Str b) :
    (C.code P K).scheme.read f j r s t = save f (C.reader f (j,.inl (r,s)) t) := by
  simp only [code,Programs.scheme,Ingredients.read,Ingredients.literal,reader,fullRead,
    gc,leaf,save,load_store]

theorem key_correct {η : ℝ} (f : Query n) (h : (K f).Correct η)
    (j : Str l) (r s : Str k) :
    ((C.code P K).secret f j r s).pr (fun v => ¬(C.code P K).scheme.ReadGood f j r s v) ≤ η := by
  apply le_trans _ (h (j,.inl (r,s)))
  change (((K f).issue (j,.inl (r,s))).map string).pr (fun v => ¬(C.code P K).scheme.ReadGood f j r s v) ≤ _
  rw [Law.pr_map]
  apply Law.pr_mono
  intro z bad ok
  apply bad
  intro u
  rw [read_encoded]
  change save f ((K f).eval (unstring _ (string z)) u) = _
  rw [unstring_string,ok]

theorem simultaneous {η : ℝ} (hη : 0 ≤ η) (hs : P.Correct η) (hr : ∀ f, (K f).Correct η)
    {Q : ℕ} (R : M × Str P.width → Ingredients.Requests (Query n) (Issued l (Query n) BitsOut) Q) :
    let I := (C.code P K).scheme
    (I.setup.ex fun w => I.failure w.1 w.2 (R w.1)) ≤ (Q+1:ℝ)*η :=
  (C.code P K).scheme.simultaneous hη (C.gc_correct P K)
    (fun m r => hs (m,.inl r)) (fun f => C.key_correct P K f (hr f)) R

end Core
end CompactFE.Dynamic
