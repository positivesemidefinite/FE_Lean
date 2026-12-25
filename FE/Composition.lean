module
public import FE.ConcreteNet
public import FE.Selective
@[expose] public section


/-! A finite instance for arbitrary gate tables of one input, gate and
output size. The obfuscator, generators and circuit bounds remain explicit. -/
noncomputable section
namespace CompactFE.Concrete
open Complexity Cryptography Programs Dialogue
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1100000

abbrev Circuit (n o s : ℕ) := Gates (Fin n) (Fin o) s
abbrev Tape (n k o s : ℕ) := GC.Randomness n k (GC.Nodes n o s)
abbrev Table (n k o s : ℕ) := Pke.Garble.Garbled k (GC.Nodes n o s) (Fin o)
abbrev Pad (n k o s : ℕ) := Str k → Pke.Garble.Pads k (GC.Nodes n o s)
abbrev Code (n a b k l o s : ℕ) (M U V : Type) :=
  Programs n a b k l (Circuit n o s) (Str o) M (Tape n k o s) (Table n k o s) U V

variable {n a b k l o s Q S B c : ℕ} {M U V : Type}
variable {η ε γ ζ : ℝ} (D : Code n a b k l o s M U V)
variable (A : Observer M U n b k l (Circuit n o s) V)
variable (hn : 2 ≤ n) (pad : Pad n k o s)

def net (hn : 2 ≤ n) (f : Circuit n o s) := GC.explicitNet f hn

def sim (hn : 2 ≤ n) (pad : Pad n k o s) (f : Circuit n o s) (y : Str o) :=
  law (GC.fake pad (net hn f) y)

structure Layout (hn : 2 ≤ n) (pad : Pad n k o s) : Prop where
  eval : D.eval = fun f => f.run
  encode : D.garble = fun f => GC.encode pad (net hn f)
  decode : D.decode = fun f => GC.decode pad (net hn f)

theorem correct (layout : Layout D hn pad) : D.scheme.GarblingCorrect := by
  intro f r t x
  simp only [Programs.scheme,layout.eval,layout.encode,layout.decode]
  exact GC.correct pad _ f.run (GC.explicit_correct f hn) (leaf D.G (D.E f) r t) x

variable [Bits M] [Bits U] [Bits V]

structure Obfuscations (S : ℕ) (η ε : ℝ) : Prop where
  sender : ∀ m r, (D.fullPublic m r).pr (fun u => ¬D.scheme.SendGood m r u) ≤ η
  reader : ∀ f j r s, (D.secret f j r s).pr (fun v => ¬D.scheme.ReadGood f j r s v) ≤ η
  pub : ∀ m r t, D.scheme.send m r = cutSend D.G D.R (D.tag m) (cut D.G r t) →
    Indist S ε (D.fullPublic m r) (D.puncturePublic m (cut D.G r t))
  key : ∀ f j r s t, D.scheme.read f j r s =
      cutRead D.G D.R D.P D.inner f j (cut D.G r t) (cut D.G s t) (D.scheme.read f j r s t) →
    Indist S ε (D.secret f j r s)
      (D.punctureSecret f j (cut D.G r t) (cut D.G s t) (D.scheme.read f j r s t))

structure Generators (pad : Pad n k o s) (S B c Q : ℕ) (γ ζ : ℝ) : Prop where
  tag : Indist S γ D.tags (D.maps.prod (unif (Str b)))
  tree : Pseudorandom (law D.G) B ζ
  root : Pseudorandom (law D.R) B ζ
  tape : ∀ f, Pseudorandom (law (D.E f)) B ζ
  masks : ∃ out : Str k → Lbl k, D.P = leaf D.G out ∧
    Pseudorandom (law out) B ζ ∧ HasCirc out c
  rows : Pseudorandom (law pad) B ζ
  treeCost : HasCirc D.G c
  rootCost : HasCirc D.R c
  tapeCost : ∀ f, HasCirc (D.E f) c
  room : S + 1*c + (1*b + 1)*(b*c) ≤ B
  maskRoom : S + Q*c + Q*(l*c) ≤ B
  gcRoom : S + (2*S+1)*2 ≤ B

structure ObserverCost (Q S : ℕ) : Prop where
  first : ∀ i, D.Costs A i Q S
  maskCost : ∀ (j : IDs Q l), Function.Injective j → ∀ m u t p v z i,
    Testable S (fun pad => Literals.rows D.P j (D.fiber A Q m u t v) D.tables
      (D.literalPost p t j) (side i v) z (transpose pad))
  garbleCost : ∀ (j : IDs Q l), Function.Injective j → ∀ m u t p v z i,
    Fits S (D.fiber A Q m u t v z) (Literals.release D.P j (D.literalPost p t j) z)
      (fun _ => Literals.selected D.tables (side i v))

def missingLoss (b : ℕ) (ζ : ℝ) := ((2*(1*b+1)*b+1 : ℕ):ℝ)*ζ
def maskingLoss (Q l : ℕ) (ζ : ℝ) := (Q:ℝ)*(l*ζ) + Q*ζ
def tableLoss (n o s : ℕ) (ζ : ℝ) := n*ζ + Fintype.card (GC.Nodes n o s)*ζ

theorem private_inputs (layout : Layout D hn pad) (gen : Generators D pad S B c Q γ ζ)
    (cost : ObserverCost D A Q S) :
    D.Private A S Q (maskingLoss Q l ζ) (tableLoss n o s ζ) (sim hn pad) := by
  refine ⟨?_,?_,cost.maskCost,cost.garbleCost⟩
  · intro j hj
    obtain ⟨out,ho,sec,hc⟩ := gen.masks
    rw [ho]
    exact hidden_pads D.G out gen.tree (Indist.mono sec (by have := gen.maskRoom; omega) le_rfl)
      gen.treeCost hc gen.maskRoom hj
  · intro x f
    unfold Literals.selected Programs.tables
    rw [layout.encode,layout.eval]
    exact GC.privacy pad (net hn f) f.run (GC.explicit_correct f hn) x gen.rows gen.gcRoom

theorem program_security (obf : Obfuscations D S η ε) (gen : Generators D pad S B c Q γ ζ) :
    D.Security S η ε γ (missingLoss b ζ) :=
  ⟨obf.sender,gen.tag,obf.pub,obf.key,
   (fun t => omitted D.G D.R t gen.tree gen.root gen.treeCost gen.rootCost gen.room),
   (fun t f => omitted D.G (D.E f) t gen.tree (gen.tape f) gen.treeCost (gen.tapeCost f) gen.room)⟩

theorem adaptive (layout : Layout D hn pad) (obf : Obfuscations D S η ε)
    (gen : Generators D pad S B c Q γ ζ) (cost : ObserverCost D A Q S) (he : 0 ≤ ε) :
    |accept D.eval A false D.scheme.real - accept D.eval A true D.scheme.real| ≤
      2*loss a b Q η ε γ (missingLoss b ζ) +
      2^(2*n+1)*(n*maskingLoss Q l ζ + Q*tableLoss n o s ζ) + (Q.choose 2:ℝ)/2^l := by
  have hz := Indist.nonneg gen.tree
  exact D.finite_adaptive A (program_security D pad obf gen) cost.first
    (private_inputs D A hn pad layout gen cost) he (by unfold missingLoss; positivity)
    (by unfold maskingLoss; positivity) (by unfold tableLoss; positivity)

omit [Bits M] in
theorem simultaneous (layout : Layout D hn pad) (obf : Obfuscations D S η ε)
    (he : 0 ≤ η) (B : M × U → Ingredients.Requests (Circuit n o s) (Issued l (Circuit n o s) V) Q) :
    (D.scheme.setup.ex fun z => D.scheme.failure z.1 z.2 (B z.1)) ≤ (Q+1:ℝ)*η :=
  D.scheme.simultaneous he (correct D hn pad layout) obf.sender obf.reader B

end CompactFE.Concrete
