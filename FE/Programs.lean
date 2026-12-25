module
public import FE.Observer
@[expose] public section


/-! Section 4.2 with a concrete binary-tree PRF and explicit real and
punctured descriptions. The type W is a common tape space for a finite
experiment, with unused bits ignored by shorter circuits. -/
noncomputable section
namespace CompactFE
open Cryptography Complexity Dialogue
open scoped Classical
variable {n a b k l Q S : ℕ} {F Y M W T U V : Type} {ε : ℝ}

/-- The output of one tree is uniform given its siblings up to the loss
of the puncturing theorem. Drop the redundant singleton index. -/
def Omitted [Bits Y] [Finite Y] [Nonempty Y]
    (G : Str k → Str k × Str k) (out : Str k → Y) (t : Str b) (S : ℕ) (ε : ℝ) :=
  Indist S ε (law fun r => (cut G r t, leaf G out r t))
    ((law fun r => cut G r t).prod (unif Y))

theorem omitted [Bits Y] [Finite Y] [Nonempty Y] (G : Str k → Str k × Str k)
    (out : Str k → Y) (t : Str b) {B c : ℕ}
    (hg : Pseudorandom (law G) B ε) (he : Pseudorandom (law out) B ε)
    (cg : HasCirc G c) (ce : HasCirc out c) (budget : S + 1*c + (1*b + 1)*(b*c) ≤ B) :
    Omitted G out t S ((2 * (1*b + 1) * b + 1 : ℕ) * ε) := by
  have h := hidden_leaf G out hg he cg ce budget t
  have m := Indist.map_proj h (f := fun z => (z.1, z.2 0)) (by fun_prop)
  have e := law_apply (K := fun _ : Fin 1 => Y) 0
  unfold Omitted
  exact m.trans (δ := 0) (Indist.of_eq (by
    change (law fun r => cut G r t).prod (law fun p : Fin 1 → Y => p 0) = _
    rw [e])) |>.mono le_rfl (add_zero _).le

structure Programs (n a b k l : ℕ) (F Y M W T U V : Type) where
  eval : F → Str n → Y
  maps : Law M
  tag : M → Str a → Str b
  G : Str k → Str k × Str k
  R : Str k → Bundle n k
  E : F → Str k → W
  P : Mask k l
  garble : F → W → Literal n k T
  decode : F → T → Active n k → Y
  fullPublic : M → Str k → Law U
  secret : F → Str l → Str k → Str k → Law V
  sendEval : U → Str a → Rows n k
  readEval : F → V → Str b → Literal n k T
  puncturePublic : M → Siblings b k → Law U
  punctureSecret : F → Str l → Siblings b k → Siblings b k → Literal n k T → Law V

namespace Programs
variable (D : Programs n a b k l F Y M W T U V)

def scheme : Ingredients n a b k l F Y M T U V where
  eval := D.eval
  maps := D.maps
  tag := D.tag
  R := leaf D.G D.R
  P := D.P
  garble f s t := D.garble f (leaf D.G (D.E f) s t)
  decode := D.decode
  packSend := D.fullPublic
  packRead := D.secret
  sendEval := D.sendEval
  readEval := D.readEval

def inner (f : F) (s : Str k) := D.garble f (D.E f s)

theorem sender (m : M) (r : Str k) (t : Str b) (h : t ∉ Set.range (D.tag m)) :
    D.scheme.send m r = cutSend D.G D.R (D.tag m) (cut D.G r t) :=
  send_eq D.G D.R _ _ h

theorem reader (f : F) (j : Str l) (r s : Str k) (t : Str b) :
    D.scheme.read f j r s =
      cutRead D.G D.R D.P D.inner f j (cut D.G r t) (cut D.G s t) (D.scheme.read f j r s t) :=
  read_eq D.G D.R D.P D.inner f j r s t

abbrev Observer (aM aU : Type) (n b k l : ℕ) (F V : Type) :=
  aM × aU → Play (Str n) F (Issued l F V) (CT b n k)

variable (A : Observer M U n b k l F V) (i : Bool)
def watch (Q : ℕ) (m : M) (u : U) (t : Str b) (w : Bundle n k) :=
  monitor D.eval (fun x => (t,chooseRows (outer w) x)) i (A (m,u)) (fun _ => True) none Q

def emit (j : Str l) (f : F) (v : V) : Law (Issued l F V) := .pure (f,j,v)
def originals (r : Str k) (j : Str l) (f : F) := (unif (Str k)).bind (D.secret f j r)
def ordinary (r : Str k) (j : Str l) (f : F) := (D.originals r j f).bind (emit j f)

/-- At the special point the program is determined by the two sibling
keys and the literal alone. -/
def issueAt (p : Siblings b k) (w : Bundle n k) (j : Str l) (f : F)
    (z : Siblings b k × W) : Law V :=
  D.punctureSecret f j p z.1 (D.scheme.literal j w (D.garble f z.2))
def missing (t : Str b) (f : F) :=
  law fun s => (cut D.G s t,leaf D.G (D.E f) s t)
def replaced (p : Siblings b k) (w : Bundle n k) (t : Str b) (j : Str l) (f : F) :=
  (D.missing t f).bind (D.issueAt p w j f)
def answer (p : Siblings b k) (j : Str l) (f : F) (q : Siblings b k) (z : Literal n k T) :=
  (D.punctureSecret f j p q z).bind (emit j f)
def after (p : Siblings b k) (w : Bundle n k) (j : Str l) (f : F)
    (z : Siblings b k × W) := (D.issueAt p w j f z).bind (emit j f)

variable [Finite W] [Nonempty W]
def post (p : Siblings b k) (t : Str b) (j : Str l) (f : F) (z : Literal n k T) :=
  (unif (Str k)).bind fun s => D.answer p j f (cut D.G s t) z
def fresh (p : Siblings b k) (t : Str b) (w : Bundle n k) (j : Str l) (f : F) :=
  (law (D.garble f)).bind fun g => D.post p t j f (D.scheme.literal j w g)

theorem fresh_eq (p : Siblings b k) (t : Str b) (w : Bundle n k) (j : Str l) (f : F) :
    D.fresh p t w j f =
      ((law fun s => cut D.G s t).prod (unif W)).bind (D.after p w j f) :=
  Law.bind_comm (unif W) (unif (Str k)) (fun ω s =>
    D.answer p j f (cut D.G s t) (D.scheme.literal j w (D.garble f ω)))

end Programs
end CompactFE
