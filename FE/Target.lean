module
public import FE.Asymptotic
@[expose] public section


/-! The unbounded circuit-family target. Its last declaration is a proposition,
not a proof. Uniform algorithms use the archive's explicit Turing machine
definition. A nonuniform observer is a deterministic transition circuit
with arbitrary advice, a state register and a polynomial clock. -/
noncomputable section
namespace CompactFE.Target
open Cryptography Complexity Filter
open scoped Classical

abbrev Index := ℕ × ℕ
abbrev BitsOut := List F2

def dim (u : ℚ) (s : ℕ) := 4 ^ max 1 (Nat.clog 4 ⌈(s:ℝ)^(u:ℝ)⌉₊)
def shortDim (u : ℚ) (p : Index) := dim u (Nat.clog 2 (p.1+2))
def longDim (u : ℚ) (selective : Bool) (p : Index) :=
  dim u (if selective then p.1+2 else p.1+p.2+2)
def a (u : ℚ) (p : Index) := shortSeed (shortDim u p)
def b (u : ℚ) (p : Index) := 2*a u p
def k (u : ℚ) (sel : Bool) (p : Index) := longSeed (longDim u sel p)
def publicLimit (sel : Bool) (c : ℕ) (p : Index) :=
  if sel then max 1 p.2 * (p.1+2)^c else (p.1+p.2+2)^c

abbrev Key (p : Index) := Issued p.1 (Query p.2) BitsOut
abbrev Cipher (u : ℚ) (sel : Bool) (p : Index) := CT (b u p) p.2 (k u sel p)
abbrev Pub (u : ℚ) (w : Index → ℕ) (p : Index) :=
  PublicMatrix (shortDim u p) × Str (w p)

structure Family (u : ℚ) (sel : Bool) where
  width : Index → ℕ
  code : ∀ p : Index, Programs p.2 (a u p) (b u p) (k u sel p) p.1
    (Query p.2) Answer (PublicMatrix (shortDim u p)) BitsOut BitsOut (Str (width p)) BitsOut
  evaluates : ∀ p, (code p).eval = queryEval
  uniformMatrix : ∀ p, (code p).maps = unif _
  publicMap : ∀ p, ∃ f : Str (coins (shortDim u p)) → Reply (shortDim u p),
    ∃ h : b u p ≤ samples (shortDim u p)*ell (shortDim u p), (code p).tag = generator h f

variable {u : ℚ} {sel : Bool} (D : Family u sel)

def Family.encrypt (p : Index) (z : Pub u D.width p × Str p.2 × Str (a u p)) :=
  (D.code p).scheme.enc z.1 z.2.1 z.2.2

structure Uniform : Prop where
  setup : Samplable (fun p => (D.code p).scheme.setup)
  issue : PPT (fun p (z : Str (k u sel p) × Query p.2) => (D.code p).scheme.keygen z.1 z.2)
  enc : Efficient D.encrypt
  dec : Efficient (fun p (z : Key p × Cipher u sel p) => (D.code p).scheme.dec z.1 z.2)
  compact : ∃ c : ℕ, ∀ p : Index,
    (samples (shortDim u p) * shortDim u p * ell (shortDim u p) + D.width p ≤ publicLimit sel c p) ∧
    b u p + p.2 * (1+k u sel p) ≤ publicLimit sel c p ∧
    HasCirc (D.encrypt p) (publicLimit sel c p)

def legal {p : Index} (size : ℕ) :
    {q : ℕ} → Ingredients.Requests (Query p.2) (Key p) q → Prop
  | _, .stop => True
  | _, .ask f next => querySize f ≤ size ∧ ∀ z, legal (p := p) size (next z)

def Correct : Prop :=
  ∀ c e : ℕ, ∀ᶠ l : ℕ in atTop, ∀ n ≤ (l+2)^c, ∀ q ≤ (l+2)^c,
    ∀ B : Pub u D.width (l,n) → Ingredients.Requests (Query n) (Key (l,n)) q,
    (∀ pk, legal (p := (l,n)) ((l+2)^c) (B pk)) →
    let I := (D.code (l,n)).scheme
    (I.setup.ex fun z => I.failure z.1 z.2 (B z.1)) ≤ 1/(l:ℝ)^e

def buffer {X : Type} [Coded X] (w : ℕ) (x : X) : Str w :=
  fun i => if (encode x)[i.val]?.getD false then 1 else 0
def request {n w : ℕ} (x : Str w) : Option (Query n) :=
  if h : ∃ f : Query n, encode f <+: List.ofFn (fun j => decide (x j = 1))
  then some h.choose else none

theorem request_unique {n : ℕ} (f g : Query n) {t : List Bool}
    (hf : encode f <+: t) (hg : encode g <+: t) : f = g := by
  obtain ⟨x,hx⟩ := hf
  obtain ⟨y,hy⟩ := hg
  exact enc_injective (Tree.word_append_inj (x := enc f) (y := enc g)
    (u := x) (v := y) (hx.trans hy.symm)).1

abbrev Step (n w : ℕ) := Str w × Str w → Str w × Bool × Bool × Str w × Str n × Str n

/-- All paths are clocked. The two control bits specify halt with a bit,
ask with a circuit description, or challenge with an ordered pair. -/
def interact {n w : ℕ} {K C : Type} [Coded K] [Coded C] (step : Step n w) :
    ℕ → Str w → Str w → Play (Str n) (Query n) K C
  | 0, _, _ => .halt false
  | fuel+1, st, msg =>
    let z := step (st,msg)
    if z.2.1 then .halt z.2.2.1
    else if z.2.2.1 then .challenge z.2.2.2.2 fun ct =>
      interact step fuel z.1 (buffer w ct)
    else match request z.2.2.2.1 with
      | none => .halt false
      | some f => .ask f fun sk => interact step fuel z.1 (buffer w sk)

def Secure : Prop :=
  ∀ c e : ℕ, ∀ᶠ l : ℕ in atTop, ∀ n ≤ (l+2)^c, ∀ w ≤ (l+2)^c, ∀ step : Step n w,
    HasCirc step ((l+2)^c) →
    let A := fun pk : Pub u D.width (l,n) =>
      interact (K := Key (l,n)) (C := Cipher u sel (l,n)) step ((l+2)^c) 0 (buffer w pk)
    (sel = true → ∃ v, ∀ pk, Announces v (A pk)) →
    let E := (D.code (l,n)).scheme.real
    |accept queryEval A false E - accept queryEval A true E| ≤ 1/(l:ℝ)^e

def Satisfies := Uniform D ∧ Correct D ∧ Secure D

/-- The outstanding statement. There is no bound on the circuits, the
number of requests, or the observer size in the parameters of setup. -/
def Theorem41 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 → Assumption21 ρ →
    ∃ u : ℚ, 1/ρ < (u:ℝ) ∧ ∀ sel : Bool, ∃ D : Family u sel, Satisfies D
end CompactFE.Target
