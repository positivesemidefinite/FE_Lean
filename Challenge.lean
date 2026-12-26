module
public import Mathlib.Tactic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Archimedean
public import Mathlib.Analysis.Asymptotics.SuperpolynomialDecay

@[expose] public section
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000

-- Shared.Probability.Definitions
section
structure Law (α : Type*) where
  ex : (α → ℝ) → ℝ
  isAverage : ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (x : ι → α),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ φ, ex φ = ∑ i, p i * φ (x i)
variable {α β γ ι : Type*}
namespace Law
def pr (μ : Law α) (E : α → Prop) : ℝ := μ.ex fun a => if E a then 1 else 0
def mass (μ : Law α) (a : α) : ℝ := μ.pr (· = a)
theorem finite_support (μ : Law α) : {a | μ.mass a ≠ 0}.Finite := by
  obtain ⟨ι, _, p, x, -, -, h⟩ := μ.isAverage
  refine (Set.finite_range x).subset fun a ha => ?_
  by_contra hx
  exact ha ((h _).trans (Finset.sum_eq_zero fun i _ => by rw [if_neg fun e => hx ⟨i, e⟩, mul_zero]))
def support (μ : Law α) : Finset α := μ.finite_support.toFinset
theorem ex_eq_sum_support (μ : Law α) (φ : α → ℝ) : μ.ex φ = ∑ a ∈ μ.support, μ.mass a * φ a := by
  classical
  obtain ⟨ι, _, p, x, -, -, h⟩ := μ.isAverage
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.univ.image x)) fun a _ ha => by
    rw [show μ.mass a = 0 by simpa [support] using ha, zero_mul]]
  simp only [mass, pr, h, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp
theorem mass_nonneg (μ : Law α) (a : α) : 0 ≤ μ.mass a := by
  obtain ⟨ι, _, p, x, hp, -, h⟩ := μ.isAverage
  exact (h _).ge.trans' (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (by split_ifs <;> norm_num))
theorem sum_support_mass (μ : Law α) : ∑ a ∈ μ.support, μ.mass a = 1 := by
  obtain ⟨ι, _, p, x, -, hp, h⟩ := μ.isAverage
  simpa [h, hp] using (μ.ex_eq_sum_support fun _ => 1).symm
def ofFinset (s : Finset α) (p : α → ℝ) (nonneg : ∀ a ∈ s, 0 ≤ p a) (total : ∑ a ∈ s, p a = 1) : Law α where
  ex φ := ∑ a ∈ s, p a * φ a
  isAverage :=
    have sum (f : α → ℝ) : ∑ a ∈ s, f a = ∑ i, f (s.equivFin.symm i) :=
      (Finset.sum_coe_sort s f).symm.trans (Equiv.sum_comp s.equivFin.symm fun a => f a).symm
    ⟨Fin s.card, inferInstance, fun i => p (s.equivFin.symm i), fun i => s.equivFin.symm i,
      fun i => nonneg _ (s.equivFin.symm i).2, (sum p).symm.trans total, fun _ => sum _⟩
protected def pure (a : α) : Law α where
  ex φ := φ a
  isAverage := ⟨Unit, inferInstance, fun _ => 1, fun _ => a, by simp⟩
protected def bind (μ : Law α) (f : α → Law β) : Law β where
  ex φ := μ.ex fun a => (f a).ex φ
  isAverage := by
    obtain ⟨ι, _, p, x, p0, p1, hp⟩ := μ.isAverage
    choose κ fin q y q0 q1 hq using fun i => (f (x i)).isAverage
    refine ⟨Σ i, κ i, inferInstance, fun k => p k.1 * q k.1 k.2, fun k => y k.1 k.2,
      fun k => mul_nonneg (p0 _) (q0 _ _), ?_, fun φ => ?_⟩
    · rw [Fintype.sum_sigma]
      refine Eq.trans (Finset.sum_congr rfl ?_) p1
      intro i _
      change (∑ j, p i * q i j) = p i
      rw [← Finset.mul_sum, q1, mul_one]
    · rw [hp, Fintype.sum_sigma]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [hq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm
def map (μ : Law α) (f : α → β) : Law β := μ.bind fun a => Law.pure (f a)
def prod (μ : Law α) (ν : Law β) : Law (α × β) := μ.bind fun a => ν.map fun b => (a, b)
def pi [Finite ι] {α : ι → Type*} (μ : ∀ i, Law (α i)) : Law (∀ i, α i) :=
  letI := Fintype.ofFinite ι
  ofFinset (Fintype.piFinset fun i => (μ i).support) (fun x => ∏ i, (μ i).mass (x i))
    (fun _ _ => Finset.prod_nonneg fun _ _ => mass_nonneg _ _)
    (by rw [← Finset.prod_univ_sum]; exact Finset.prod_eq_one fun i _ => sum_support_mass _)
abbrev iid (μ : Law α) (ι : Type*) [Finite ι] : Law (ι → α) := pi fun _ => μ
end Law
def unifOn (s : Finset α) (h : s.Nonempty) : Law α :=
  .ofFinset s (fun _ => (s.card : ℝ)⁻¹) (fun _ _ => by positivity) (by simp [h.ne_empty])
def unif (Ω : Type*) [Finite Ω] [Nonempty Ω] : Law Ω :=
  letI := Fintype.ofFinite Ω
  unifOn Finset.univ Finset.univ_nonempty
def law {Ω : Type*} [Finite Ω] [Nonempty Ω] (X : Ω → α) : Law α := (unif Ω).map X
namespace Law
variable {Ω : Type*}
end Law
attribute [irreducible] Law.pi unif
end

-- Shared.Complexity.Definitions.Bits
section
namespace Complexity
abbrev F2 : Type := ZMod 2
class Bits (α : Type) : Type 1 where
  Idx : Type
  [finite : Finite Idx]
  bit : Idx → α → F2
export Bits (Idx bit)
attribute [instance] Bits.finite
instance : Bits F2 := ⟨Unit, fun _ b => b⟩
instance : Bits Bool := ⟨Unit, fun _ b => if b then 1 else 0⟩
instance {α β : Type} [Bits α] [Bits β] : Bits (α × β) :=
  ⟨Idx α ⊕ Idx β, Sum.elim (fun i x => bit i x.1) (fun i x => bit i x.2)⟩
instance {ι : Type} [Finite ι] {α : ι → Type} [∀ i, Bits (α i)] : Bits (∀ i, α i) :=
  ⟨Σ i, Idx (α i), fun p x => bit p.2 (x p.1)⟩
instance {m n α : Type} [Finite m] [Finite n] [Bits α] : Bits (Matrix m n α) := inferInstanceAs (Bits (m → n → α))
def inputs (α : Type) [Bits α] : Set (α → F2) := Set.range bit ∪ Set.range fun c _ => c
inductive AddGates {X : Type} (A : Set (X → F2)) : ℕ → Set (X → F2) → Prop
  | start : AddGates A 0 A
  | gate {n : ℕ} {S : Set (X → F2)} {a b : X → F2} (op : F2 → F2 → F2) :
      AddGates A n S → a ∈ S → b ∈ S → AddGates A (n + 1) (insert (fun x => op (a x) (b x)) S)
def HasCirc {α β : Type} [Bits α] [Bits β] (f : α → β) (s : ℕ) : Prop :=
  ∃ n ≤ s, ∃ S, AddGates (inputs α) n S ∧ ∀ j, (fun x => bit j (f x)) ∈ S
end Complexity
end

-- Shared.Cryptography.Definitions.Attackers
section
namespace Cryptography
open Complexity
abbrev Str (n : ℕ) : Type := Fin n → F2
instance (priority := low) {q : ℕ} [NeZero q] : Bits (ZMod q) :=
  ⟨Fin (Nat.clog 2 q), fun i x => (x.val / 2 ^ i.val : ℕ)⟩
variable {X Y Q R : Type} [Bits X] [Bits Y] [Bits Q] [Bits R]
def Indist (S : ℕ) (ε : ℝ) (μ ν : Law X) : Prop :=
  ∀ D : X → F2, HasCirc D S → |(μ.pr fun x => D x = 1) - ν.pr fun x => D x = 1| ≤ ε
end Cryptography
end

-- FE.Labels
section
namespace CompactFE
open Complexity Cryptography
open scoped BigOperators
variable {n k b l : ℕ}
abbrev Lbl (k : ℕ) := F2 × Str k
abbrev Rows (n k : ℕ) := Fin n → F2 → Lbl k
abbrev Active (n k : ℕ) := Fin n → Lbl k
abbrev Bundle (n k : ℕ) := Str n × (Fin n → F2 → Str k)
abbrev CT (b n k : ℕ) := Str b × Active n k
abbrev Mask (k l : ℕ) := Str k → Str l → Lbl k
def chooseRows (a : Rows n k) (x : Str n) : Active n k := fun i => a i (x i)
def unwrap (P : Mask k l) (j : Str l) (d : Rows n k) (x : Active n k) : Active n k :=
  fun i => d i (x i).1 - P (x i).2 j
end CompactFE
end

-- FE.Interaction
section
namespace CompactFE
open Complexity Cryptography
open scoped Classical
variable {X F K C Y P : Type}
inductive Play (X F K C : Type) where
  | halt (accept : Bool)
  | ask (f : F) (next : K → Play X F K C)
  | challenge (pair : X × X) (next : C → Play X F K C)
def Allowed (eval : F → X → Y) (f : F) (v : X × X) := eval f v.1 = eval f v.2
def side (i : Bool) (v : X × X) := if i then v.2 else v.1
def run (eval : F → X → Y) (keys : F → Law K) (enc : X → Law C) (i : Bool) :
    Play X F K C → (X × X → Prop) → Option (X × X) → Law (Option (X × X))
  | .halt a, ok, old => Law.pure (if a then old.filter (fun v => decide (ok v)) else none)
  | .ask f next, ok, old =>
    (keys f).bind fun k => run eval keys enc i (next k) (fun v => ok v ∧ Allowed eval f v) old
  | .challenge v next, ok, none =>
    (enc (side i v)).bind fun c => run eval keys enc i (next c) ok (some v)
  | .challenge _ _, _, some _ => Law.pure none
structure Experiment (P X F K C : Type) where
  pub : P
  issue : F → Law K
  encrypt : X → Law C
def accept (eval : F → X → Y) (A : P → Play X F K C) (i : Bool)
    (D : Law (Experiment P X F K C)) : ℝ :=
  D.ex fun e => (run eval e.issue e.encrypt i (A e.pub) (fun _ => True) none).pr
    (fun z => z ≠ none)
end CompactFE
end

-- Shared.Complexity.Definitions.Encoding
section
namespace Complexity
inductive Tree : Type
  | nil
  | node (l r : Tree)
deriving DecidableEq
namespace Tree
def word : Tree → List Bool
  | .nil => [false]
  | .node l r => true :: (l.word ++ r.word)
def ofList : List Tree → Tree
  | [] => nil
  | a :: l => node a (ofList l)
theorem word_append_inj {x y : Tree} {u v : List Bool} (h : x.word ++ u = y.word ++ v) : x = y ∧ u = v := by
  induction x generalizing y u v with
  | nil => cases y <;> simp_all [word]
  | node l r hl hr =>
    cases y with
    | nil => simp [word] at h
    | node l' r' =>
      simp only [word, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h'⟩ := hl h
      obtain ⟨rfl, h''⟩ := hr h'
      exact ⟨rfl, h''⟩
theorem word_injective : Function.Injective word := fun _ _ h =>
  (word_append_inj (u := []) (v := []) (by simpa using h)).1
theorem ofList_injective : Function.Injective ofList := by
  intro l l' h
  induction l generalizing l' with
  | nil => cases l' <;> simp_all [ofList]
  | cons a l ih =>
    cases l' with
    | nil => simp [ofList] at h
    | cons b l' =>
      obtain ⟨rfl, h'⟩ := node.inj h
      rw [ih h']
instance : LinearOrder Tree := LinearOrder.lift' word word_injective
end Tree
class Coded (β : Type) : Type where
  enc : β → Tree
  enc_injective : Function.Injective enc
export Coded (enc enc_injective)
variable {β γ : Type} [Coded β] [Coded γ]
def encode (b : β) : List Bool := (enc b).word
def codeLength (b : β) : ℕ := (encode b).length
@[reducible] def Coded.comap {δ : Type} (φ : δ → β) (h : Function.Injective φ) : Coded δ :=
  ⟨fun x => enc (φ x), enc_injective.comp h⟩
instance : Coded (List β) :=
  ⟨fun l => .ofList (l.map enc), Tree.ofList_injective.comp (List.map_injective_iff.2 enc_injective)⟩
instance : Coded (β × γ) :=
  ⟨fun p => .node (enc p.1) (enc p.2), fun _ _ h =>
    Prod.ext (enc_injective (Tree.node.inj h).1) (enc_injective (Tree.node.inj h).2)⟩
instance {δ : β → Type} [∀ b, Coded (δ b)] : Coded (Σ b, δ b) :=
  ⟨fun p => .node (enc p.1) (enc p.2), by
    rintro ⟨b, x⟩ ⟨c, y⟩ h
    obtain rfl : b = c := enc_injective (Tree.node.inj h).1
    obtain rfl : x = y := enc_injective (Tree.node.inj h).2
    rfl⟩
instance : Coded (β ⊕ γ) :=
  ⟨Sum.elim (fun b => .node .nil (enc b)) fun c => .node (.node .nil .nil) (enc c), by
    rintro (_ | _) (_ | _) h <;> simp_all [enc_injective.eq_iff]⟩
instance : Coded ℕ :=
  ⟨fun n => .ofList (List.replicate n .nil), fun _ _ h => by simpa using congrArg List.length (Tree.ofList_injective h)⟩
instance {n : ℕ} : Coded (Fin n) := .comap Fin.val Fin.val_injective
instance {n : ℕ} [NeZero n] : Coded (ZMod n) := .comap ZMod.val (ZMod.val_injective n)
@[reducible] def codeOrder (β : Type) [Coded β] : LinearOrder β := LinearOrder.lift' enc enc_injective
def sorted (s : Finset β) : List β := letI := codeOrder β; s.sort (· ≤ ·)
def allOf (β : Type) [Finite β] [Coded β] : List β := sorted (@Finset.univ β (Fintype.ofFinite β))
@[simp] theorem mem_sorted {s : Finset β} {b : β} : b ∈ sorted s ↔ b ∈ s := by simp [sorted]
@[simp] theorem mem_allOf [Finite β] (b : β) : b ∈ allOf β := by simp [allOf]
instance {ι : Type} [Finite ι] [Coded ι] {δ : ι → Type} [∀ i, Coded (δ i)] : Coded (∀ i, δ i) :=
  .comap (fun f => (allOf ι).map fun i => (⟨i, f i⟩ : Σ i, δ i)) fun _ _ h => funext fun i =>
    eq_of_heq (Sigma.mk.inj (List.map_inj_left.1 h i (mem_allOf i))).2
instance {ι κ : Type} [Finite ι] [Coded ι] [Finite κ] [Coded κ] : Coded (Matrix ι κ β) :=
  inferInstanceAs (Coded (ι → κ → β))
end Complexity
end

-- Shared.Complexity.Definitions.Netlist
section
namespace Complexity
structure Gates (ι κ : Type) (s : ℕ) : Type where
  op : Fin s → F2 → F2 → F2
  (left right : Fin s → ι ⊕ F2 ⊕ Fin s)
  out : κ → ι ⊕ F2 ⊕ Fin s
namespace Gates
variable {ι κ : Type} {s : ℕ} (C : Gates ι κ s) (x : ι → F2)
def value (g : Fin s) : F2 :=
  let read (v : ι ⊕ F2 ⊕ Fin s) : F2 := v.elim x (Sum.elim id fun g' => if g' < g then value g' else 0)
  C.op g (read (C.left g)) (read (C.right g))
termination_by g
def run : κ → F2 := fun k => (C.out k).elim x (Sum.elim id (C.value x))
instance [Coded ι] [Coded κ] [Finite κ] : Coded (Gates ι κ s) :=
  .comap (fun C : Gates ι κ s => (C.op, C.left, C.right, C.out)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl
end Gates
abbrev Netlist (ι κ : Type) : Type := Σ s, Gates ι κ s
def Netlist.run {ι κ : Type} (C : Netlist ι κ) : (ι → F2) → κ → F2 := C.2.run
end Complexity
end

-- FE.Scheme
section
namespace CompactFE
open Complexity Cryptography
open scoped Classical
variable {n a b k l : ℕ} {F Y M T U V : Type}
abbrev Query (n : ℕ) := Σ o : ℕ, Netlist (Fin n) (Fin o)
abbrev Answer := Σ o : ℕ, Str o
def queryEval (f : Query n) (x : Str n) : Answer := ⟨f.1, f.2.run x⟩
def querySize (f : Query n) := f.2.1 + f.1
abbrev Literal (n k : ℕ) (T : Type) := T × Rows n k
abbrev Issued (l : ℕ) (F V : Type) := F × Str l × V
structure Ingredients (n a b k l : ℕ) (F Y M T U V : Type) where
  eval : F → Str n → Y
  maps : Law M
  tag : M → Str a → Str b
  R : Str k → Str b → Bundle n k
  P : Mask k l
  garble : F → Str k → Str b → Literal n k T
  decode : F → T → Active n k → Y
  packSend : M → Str k → Law U
  packRead : F → Str l → Str k → Str k → Law V
  sendEval : U → Str a → Rows n k
  readEval : F → V → Str b → Literal n k T
namespace Ingredients
variable (I : Ingredients n a b k l F Y M T U V)
def setup : Law ((M × U) × Str k) :=
  I.maps.bind fun m => (unif (Str k)).bind fun r =>
    (I.packSend m r).map fun u => ((m,u),r)
def enc (pk : M × U) (x : Str n) (σ : Str a) : CT b n k :=
  (I.tag pk.1 σ, chooseRows (I.sendEval pk.2 σ) x)
def keygen (r : Str k) (f : F) : Law (Issued l F V) :=
  (unif (Str l)).bind fun j => (unif (Str k)).bind fun s =>
    (I.packRead f j r s).map fun v => (f,j,v)
def dec (sk : Issued l F V) (ct : CT b n k) : Y :=
  let w := I.readEval sk.1 sk.2.2 ct.1
  I.decode sk.1 w.1 (unwrap I.P sk.2.1 w.2 ct.2)
def real : Law (Experiment (M × U) (Str n) F (Issued l F V) (CT b n k)) :=
  I.setup.map fun z => ⟨z.1, I.keygen z.2, fun x => law (I.enc z.1 x)⟩
def KeyGood (pk : M × U) (f : F) (sk : Issued l F V) : Prop :=
  ∀ x σ, I.dec sk (I.enc pk x σ) = I.eval f x
inductive Requests (Q K : Type) : ℕ → Type where
  | stop {q} : Requests Q K q
  | ask {q} (f : Q) (next : K → Requests Q K q) : Requests Q K (q+1)
def failure (pk : M × U) (r : Str k) : {q : ℕ} → Requests F (Issued l F V) q → ℝ
  | _, .stop => 0
  | _, .ask f next => (I.keygen r f).ex fun sk =>
    if I.KeyGood pk f sk then failure pk r (next sk) else 1
end Ingredients
end CompactFE
end

-- Shared.Complexity.Definitions.TuringMachine
section
namespace Complexity
inductive Move
  | left | stay | right
def Move.offset : Move → Int
  | .left => -1
  | .stay => 0
  | .right => 1
structure TuringMachine.Action (states tapes : Nat) where
  next : Option (Fin states)
  inputMove : Move
  write : Fin tapes → Option Bool
  move : Fin tapes → Move
  print : Option Bool
structure TuringMachine where
  (states tapes : Nat)
  start : Fin states
  action : Fin states → Option Bool → (Fin tapes → Option Bool) → TuringMachine.Action states tapes
namespace TuringMachine
structure Config (M : TuringMachine) where
  state : Option (Fin M.states)
  inputHead : Nat
  tape : Fin M.tapes → Int → Option Bool
  head : Fin M.tapes → Int
  output : List Bool
def inputCell (x : List Bool) : Nat → Option Bool
  | 0 => none
  | i + 1 => x[i]?
def step (M : TuringMachine) (x : List Bool) (c : M.Config) : M.Config :=
  match c.state with
  | none => c
  | some q =>
    let a := M.action q (inputCell x c.inputHead) fun k => c.tape k (c.head k)
    { state := a.next
      inputHead := min (c.inputHead + a.inputMove.offset).toNat (x.length + 1)
      tape := fun k i => if i = c.head k then a.write k else c.tape k i
      head := fun k => c.head k + (a.move k).offset
      output := c.output ++ a.print.toList }
def run (M : TuringMachine) (x : List Bool) : Nat → M.Config
  | 0 => { state := some M.start, inputHead := 1, tape := fun _ _ => none, head := fun _ => 0, output := [] }
  | t + 1 => M.step x (M.run x t)
def Outputs (M : TuringMachine) (x y : List Bool) (t : Nat) : Prop :=
  (M.run x t).state = none ∧ (M.run x t).output = y
end TuringMachine
end Complexity
end

-- Shared.Complexity.Definitions.PolyTime
section
namespace Complexity
variable {α γ : Type} [Coded α] [Coded γ] {β : α → Type} [∀ a, Coded (β a)]
def TuringMachine.ComputesIn (M : TuringMachine) (f : ∀ a, β a) (T : α → ℕ) : Prop :=
  ∀ a, M.Outputs (encode a) (encode (f a)) (T a)
def PolyTime (f : ∀ a, β a) : Prop :=
  ∃ (M : TuringMachine) (c : ℕ), M.ComputesIn f fun a => (codeLength a + 1) ^ c
end Complexity
end

-- Shared.Cryptography.Definitions.Algorithms
section
namespace Cryptography
open Complexity
section
variable {α : Type} [Coded α] {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)]
def Efficient (f : ∀ a, X a → Y a) : Prop := PolyTime fun p : Σ a, X a => f p.1 p.2
def Samplable (μ : ∀ a, Law (Y a)) : Prop :=
  ∃ (coins : α → ℕ) (g : ∀ a, Str (coins a) → Y a), PolyTime coins ∧ Efficient g ∧ ∀ a, μ a = law (g a)
end
def PPT {α : Type} [Coded α] {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] (f : ∀ a, X a → Law (Y a)) : Prop :=
  Samplable fun p : Σ a, X a => f p.1 p.2
end Cryptography
end

-- Shared.Cryptography.Definitions.NoisyEquations
section
namespace Cryptography
open Complexity Matrix
structure NoisyEquations (R ι κ : Type) where
  matrix : Law (Matrix ι κ R)
  secret : Law (κ → R)
  error : Law (ι → R)
namespace NoisyEquations
variable {R ι κ : Type} [Semiring R] [Fintype κ] (P : NoisyEquations R ι κ)
def planted : Law ((Matrix ι κ R × (ι → R)) × (κ → R)) :=
  P.matrix.bind fun A => P.secret.bind fun s => P.error.map fun e => ((A, A *ᵥ s + e), s)
def sample : Law (Matrix ι κ R × (ι → R)) := P.planted.map Prod.fst
variable [Finite ι] [Bits R]
def DecisionHard [Finite R] (S : ℕ) (ε : ℝ) : Prop := Indist S ε P.sample (P.matrix.prod (unif (ι → R)))
end NoisyEquations
def lwe (q : ℕ) [NeZero q] (k m : ℕ) (χ : Law (ZMod q)) : NoisyEquations (ZMod q) (Fin m) (Fin k) :=
  ⟨unif _, unif _, χ.iid (Fin m)⟩
end Cryptography
end

-- Shared.Cryptography.Pseudorandom.Tree
section
namespace Cryptography
open Complexity
variable {K X Y Z ι : Type} {G : K → K × K} {l S S' c : ℕ} {ε δ : ℝ}
def halfAt (u : K × K) (b : F2) : K := if b = 1 then u.2 else u.1
def ggm (G : K → K × K) (k : K) (p : List F2) : K := p.foldl (fun k b => halfAt (G k) b) k
variable [Bits K]
variable [Finite K] [Nonempty K]
end Cryptography
end

-- Shared.Cryptography.Pseudorandom.Puncturing
section
namespace Cryptography
open Complexity
variable {K K' X Y Z : Type} {G : K → K × K} {l t S S' c : ℕ} {ε δ : ℝ}
abbrev PuncturedKey (t l : ℕ) (K : Type) : Type := (Fin t → Str l) × (Fin t × Fin l → K)
section
variable [Zero K]
open Classical
end
end Cryptography
end

-- FE.Trees
section
namespace CompactFE
open Cryptography Complexity
open scoped Classical
variable {n a b k l S S' c : ℕ} {ε : ℝ} {Y T F : Type}
abbrev Siblings (b k : ℕ) := PuncturedKey 1 b (Str k)
variable (G : Str k → Str k × Str k)
def leaf (expand : Str k → Y) (r : Str k) (t : Str b) := expand (ggm G r (List.ofFn t))
variable (R : Str k → Bundle n k)
variable (P : Mask k l) (garble : F → Str k → Literal n k T)
end CompactFE
end

-- FE.Programs
section
namespace CompactFE
open Cryptography Complexity
open scoped Classical
variable {n a b k l Q S : ℕ} {F Y M W T U V : Type} {ε : ℝ}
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
variable [Finite W] [Nonempty W]
end Programs
end CompactFE
end

-- FE.Selective
section
namespace CompactFE
open Cryptography Complexity
open scoped Classical
variable {X Y F K C : Type} {q : ℕ}
def Announces (v : X × X) : Play X F K C → Prop
  | .halt _ => True
  | .ask _ next => ∀ k, Announces v (next k)
  | .challenge w _ => w = v
end CompactFE
end

-- FE.LWE
section
namespace CompactFE
open Complexity Cryptography Filter
def ell (d : ℕ) := 8 * Nat.log 2 d
def modulus (d : ℕ) := 2 ^ ell d
instance (d : ℕ) : NeZero (modulus d) := ⟨by unfold modulus; positivity⟩
def samples (d : ℕ) := 4 * (d+1) * ell d
def level (ρ : ℝ) (d : ℕ) := ⌊(d : ℝ) ^ ρ⌋₊
def coins (d : ℕ) := Nat.clog 2 ((2*d^2+1)^samples d) + 2*d
def shortSeed (d : ℕ) := d * ell d + coins d
def longSeed (d : ℕ) := samples d * d * ell d + shortSeed d
def weight (d : ℕ) (z : ℤ) := Real.exp (-Real.pi * (z:ℝ)^2 / (d:ℝ)^2)
def fibre (d : ℕ) (r : ZMod (modulus d)) : ℝ :=
  ∑' z : ℤ, if (z : ZMod (modulus d)) = r then weight d z else 0
theorem weight_summable {d : ℕ} (hd : 0 < d) : Summable (weight d) := by
  let c := Real.pi / (d : ℝ) ^ 2
  have hc : 0 < c := by unfold c; positivity
  have h : Summable fun t : ℕ => Real.exp (-c * t) := by
    simpa using Real.summable_pow_mul_exp_neg_nat_mul 0 hc
  have hn : Summable fun t : ℕ => weight d t := by
    apply h.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    intro t
    rw [Int.cast_natCast, Real.exp_le_exp]
    have ht : (t : ℝ) ≤ (t : ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) t
    calc
      _ = -c * (t : ℝ)^2 := by unfold c; ring
      _ ≤ _ := mul_le_mul_of_nonpos_left ht (by linarith)
  apply summable_int_iff_summable_nat_and_neg.mpr
  exact ⟨hn, by simpa [weight] using hn⟩


theorem fibre_nonneg (d : ℕ) (r : ZMod (modulus d)) : 0 ≤ fibre d r :=
  tsum_nonneg fun z => by split_ifs <;> simp [weight, (Real.exp_pos _).le]

theorem normalizer_pos {d : ℕ} (hd : 0 < d) : 0 < ∑ r, fibre d r := by
  apply Finset.sum_pos' (fun r _ => fibre_nonneg d r)
  refine ⟨0, Finset.mem_univ _, ?_⟩
  let g := fun z : ℤ => if (z : ZMod (modulus d)) = 0 then weight d z else 0
  have h (z) : 0 ≤ g z := by unfold g; split_ifs <;> simp [weight, (Real.exp_pos _).le]
  have s : Summable g := (weight_summable hd).of_nonneg_of_le h (fun z => by
    unfold g; split_ifs <;> simp [weight, (Real.exp_pos _).le])
  exact s.tsum_pos h 0 (by simp [g, weight])

def errors (d : ℕ) (hd : 0 < d) : Law (ZMod (modulus d)) :=
  .ofFinset Finset.univ (fun r => fibre d r / ∑ t, fibre d t)
    (fun r _ => div_nonneg (fibre_nonneg d r) (normalizer_pos hd).le)
    (by rw [← Finset.sum_div, div_self (normalizer_pos hd).ne'])
def experiment (d : ℕ) (hd : 0 < d) :=
  lwe (modulus d) d (samples d) (errors d hd)
def Assumption21 (ρ : ℝ) : Prop :=
  ∀ᶠ i : ℕ in atTop,
    let d := 4^i
    (experiment d (by unfold d; positivity)).DecisionHard
      (2 ^ level ρ d) (1 / (2:ℝ) ^ level ρ d)
abbrev PublicMatrix (d : ℕ) := Matrix (Fin (samples d)) (Fin d) (ZMod (modulus d))
abbrev Reply (d : ℕ) := Fin (samples d) → ZMod (modulus d)
end CompactFE
end

-- FE.Sample
section
namespace CompactFE
open Cryptography Complexity
open scoped Classical
variable {d : ℕ}
abbrev Secret (d : ℕ) := Fin d → ZMod (modulus d)
def binary {d : ℕ} (z : ZMod (modulus d)) : Str (ell d) :=
  fun i => (z.val / 2^i.val : ℕ)
theorem binary_bijective (d : ℕ) : Function.Bijective (binary (d := d)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by rw [ZMod.card,Fintype.card_pi_const,ZMod.card]; rfl⟩
  intro u v h
  apply ZMod.val_injective
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi : i < ell d
  · have eq := congrArg (ZMod.val (n := 2)) (congrFun h ⟨i,hi⟩)
    simp only [binary, ZMod.val_natCast] at eq
    rw [eq]
  · have hm : modulus d ≤ 2^i := Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)
    rw [Nat.div_eq_of_lt (u.val_lt.trans_le hm),Nat.div_eq_of_lt (v.val_lt.trans_le hm)]
def seedEquiv (d : ℕ) : Str (shortSeed d) ≃ Secret d × Str (coins d) :=
  let split : Str (shortSeed d) ≃ Str (d * ell d) × Str (coins d) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl F2)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  let parse : Str (d * ell d) ≃ (Fin d → Str (ell d)) :=
    ⟨fun f i j => f (finProdFinEquiv (i,j)),
      fun f i => f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2,
      fun f => funext fun i => congrArg f (finProdFinEquiv.apply_symm_apply i),
      fun f => by funext i j; simp⟩
  let read := Equiv.ofBijective _ (binary_bijective d)
  split.trans ((parse.trans (Equiv.arrowCongr (Equiv.refl (Fin d)) read.symm)).prodCongr
    (Equiv.refl _))
def raw (f : Str (coins d) → Reply d) (A : PublicMatrix d) (x : Str (shortSeed d)) :=
  A.mulVec (seedEquiv d x).1 + f (seedEquiv d x).2
end CompactFE
end

-- FE.Generator
section
namespace CompactFE
open Cryptography Complexity Filter
open scoped Classical
variable {d m b : ℕ}
def serial (x : Fin m → ZMod (modulus d)) (i : Fin (m*ell d)) :=
  binary (x (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
def takeReply (h : b ≤ samples d * ell d) (x : Reply d) : Str b :=
  fun i => serial x (Fin.castLE h i)
def generator (h : b ≤ samples d * ell d) (f : Str (coins d) → Reply d)
    (A : PublicMatrix d) (x : Str (shortSeed d)) := takeReply h (raw f A x)
end CompactFE
end

-- FE.Target
section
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
abbrev Step (n w : ℕ) := Str w × Str w → Str w × Bool × Bool × Str w × Str n × Str n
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
def Theorem41 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 → Assumption21 ρ →
    ∃ u : ℚ, 1/ρ < (u:ℝ) ∧ ∀ sel : Bool, ∃ D : Family u sel, Satisfies D
end CompactFE.Target
end
theorem PalomarFE.theorem41 : CompactFE.Target.Theorem41 := by sorry
