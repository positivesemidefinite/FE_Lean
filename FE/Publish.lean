module
public import FE.Obfuscation
public import FE.Supplies
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Compile both kinds of descriptions through one short-input obfuscator.
Descriptions are indexed by the data available to their constructor.
Equality of the two programs' functions is used only in the proof. -/
noncomputable section
namespace CompactFE.Small
open Cryptography Complexity ThreeXors.Paper
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000
variable {κ c₀ a₀ z β : ℕ} {I X Y : Type}
variable {O : ∀ p : ObfuscatorParameters κ c₀,
  Str (p.length a₀) → DescriptionObfuscator p.l p.t (p.length a₀) (p.length a₀)}

abbrev Package (p : ObfuscatorParameters κ c₀) (a₀ : ℕ) := Str (p.length a₀) × Str (p.length a₀)

/-- A compiler must also make padded inputs consistent. -/
structure Compiler (l t : ℕ) (run : I → X → Y) where
  code : I → Description l t t
  input : X → Str l
  output : Str t → Y
  correct : ∀ i x, output ((code i).run (input x)) = run i x
  equiv : ∀ i j, run i = run j → (code i).run = (code j).run

variable (p : ObfuscatorParameters κ c₀)
def pack (O : ∀ q : ObfuscatorParameters κ c₀,
    Str (q.length a₀) → DescriptionObfuscator q.l q.t (q.length a₀) (q.length a₀))
    {run : I → X → Y} (C : Compiler p.l p.t run) (i : I) := publish p (O p) (C.code i)
def unpack (O : ∀ q : ObfuscatorParameters κ c₀,
    Str (q.length a₀) → DescriptionObfuscator q.l q.t (q.length a₀) (q.length a₀))
    {run : I → X → Y} (C : Compiler p.l p.t run) (w : Package p a₀) (x : X) :=
  C.output ((O p w.1).eval (w.2,C.input x))

theorem works (h : ObfuscationWorks κ c₀ a₀ z O) (hyp : p.HypothesisFor z p.m β)
    {run : I → X → Y} (C : Compiler p.l p.t run) :
    (∀ i, (pack p O C i).pr (fun w => ¬∀ x, unpack p O C w x = run i x) ≤ 1 / 2 ^ 2 ^ p.m) ∧
    (∀ i j, run i = run j → Indist (2^β) (2^p.l / 2^β + 1 / 2 ^ 2 ^ p.m)
      (pack p O C i) (pack p O C j)) := by
  obtain ⟨good,secure⟩ := finite h p β hyp
  refine ⟨fun i => ?_,fun i j e => secure _ _ (C.equiv i j e)⟩
  apply le_trans _ (good (C.code i))
  apply Law.pr_mono
  intro w fail
  by_contra he
  apply fail
  intro x
  have eq := not_not.mp (fun h => he ⟨C.input x,h⟩)
  exact (congrArg C.output eq).trans (C.correct i x)

variable {n a b k l : ℕ} {F M W T Z U V : Type}
variable (D : Programs n a b k l F Z M W T U V)

abbrev SendData (M : Type) (b k : ℕ) := M × (Str k ⊕ Siblings b k)
abbrev ReadData (n b k l : ℕ) (F T : Type) :=
  F × Str l × ((Str k × Str k) ⊕ (Siblings b k × Siblings b k × Literal n k T))

def send : SendData M b k → Str a → Rows n k
  | (m,.inl r) => D.scheme.send m r
  | (m,.inr cut) => cutSend D.G D.R (D.tag m) cut

def read : ReadData n b k l F T → Str b → Literal n k T
  | (f,j,.inl (r,s)) => D.scheme.read f j r s
  | (f,j,.inr (p,q,w)) => cutRead D.G D.R D.P D.inner f j p q w

variable (Cs : Compiler p.l p.t (send D)) (Cr : Compiler p.l p.t (read D))

def install (O : ∀ q : ObfuscatorParameters κ c₀,
    Str (q.length a₀) → DescriptionObfuscator q.l q.t (q.length a₀) (q.length a₀))
    (Cs : Compiler p.l p.t (send D)) (Cr : Compiler p.l p.t (read D)) :
    Programs n a b k l F Z M W T (Package p a₀) (Package p a₀) where
  eval := D.eval
  maps := D.maps
  tag := D.tag
  G := D.G
  R := D.R
  E := D.E
  P := D.P
  garble := D.garble
  decode := D.decode
  fullPublic m r := pack p O Cs (m,.inl r)
  secret f j r s := pack p O Cr (f,j,.inl (r,s))
  sendEval := unpack p O Cs
  readEval _ := unpack p O Cr
  puncturePublic m q := pack p O Cs (m,.inr q)
  punctureSecret f j q u w := pack p O Cr (f,j,.inr (q,u,w))

open Concrete
variable {o s : ℕ}
theorem obfuscations (D : Code n a b k l o s M U V) (Cs : Compiler p.l p.t (send D))
    (Cr : Compiler p.l p.t (read D))
    (h : ObfuscationWorks κ c₀ a₀ z O) (hyp : p.HypothesisFor z p.m β) :
    Obfuscations (install p D O Cs Cr) (2^β) (1 / 2 ^ 2 ^ p.m) (2^p.l / 2^β + 1 / 2 ^ 2 ^ p.m) := by
  obtain ⟨gs,ss⟩ := works p h hyp Cs
  obtain ⟨gr,sr⟩ := works p h hyp Cr
  exact ⟨fun m r => gs (m,.inl r), fun f j r s => gr (f,j,.inl (r,s)),
    fun m r t eq => ss (m,.inl r) (m,.inr (cut D.G r t)) eq,
    fun f j r s t eq => sr (f,j,.inl (r,s))
      (f,j,.inr (cut D.G r t,cut D.G s t,D.scheme.read f j r s t)) eq⟩

end CompactFE.Small
