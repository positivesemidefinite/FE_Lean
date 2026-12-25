module
public import FE.Interaction
public import Shared.Complexity.Definitions.Netlist
@[expose] public section


/-! The four algorithms of Section 4.2 with explicit root sharing and coins.
The obfuscator receives a description (its hardwired data), never a function
quotiented by extensional equality. The public dimensions are type indices. -/
noncomputable section
namespace CompactFE
open Complexity Cryptography
open scoped Classical
variable {n a b k l : ℕ} {F Y M T U V : Type}

/-- Each netlist carries its own output length. -/
abbrev Query (n : ℕ) := Σ o : ℕ, Netlist (Fin n) (Fin o)
abbrev Answer := Σ o : ℕ, Str o
def queryEval (f : Query n) (x : Str n) : Answer := ⟨f.1, f.2.run x⟩
def querySize (f : Query n) := f.2.1 + f.1

abbrev Literal (n k : ℕ) (T : Type) := T × Rows n k
abbrev Issued (l : ℕ) (F V : Type) := F × Str l × V

/-- M stores the public generator description. T stores the garbled table.
U and V are the two kinds of obfuscation. -/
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

def send (m : M) (r : Str k) (σ : Str a) := outer (I.R r (I.tag m σ))

def literal (j : Str l) (w : Bundle n k) (g : Literal n k T) : Literal n k T :=
  (g.1, wrap I.P j w g.2)

def read (f : F) (j : Str l) (r s : Str k) (t : Str b) : Literal n k T :=
  I.literal j (I.R r t) (I.garble f s t)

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

def GarblingCorrect : Prop :=
  ∀ f s t x, let g := I.garble f s t
             I.decode f g.1 (chooseRows g.2 x) = I.eval f x

def SendGood (m : M) (r : Str k) (u : U) : Prop := ∀ σ, I.sendEval u σ = I.send m r σ

def ReadGood (f : F) (j : Str l) (r s : Str k) (v : V) : Prop :=
  ∀ t, I.readEval f v t = I.read f j r s t

def KeyGood (pk : M × U) (f : F) (sk : Issued l F V) : Prop :=
  ∀ x σ, I.dec sk (I.enc pk x σ) = I.eval f x

theorem correct (gc : I.GarblingCorrect) {m r u f j s v}
    (hs : I.SendGood m r u) (hr : I.ReadGood f j r s v) :
    I.KeyGood (m,u) f (f,j,v) := by
  intro x σ
  simp only [dec,enc,hs σ,hr (I.tag m σ),read,send,literal,recover]
  exact gc f s (I.tag m σ) x

theorem issue_error (gc : I.GarblingCorrect) {m r u} (hs : I.SendGood m r u)
    {η : ℝ} (hr : ∀ f j s, (I.packRead f j r s).pr (fun v => ¬I.ReadGood f j r s v) ≤ η)
    (f : F) : (I.keygen r f).pr (fun sk => ¬I.KeyGood (m,u) f sk) ≤ η := by
  unfold keygen
  rw [Law.pr_bind]
  apply Law.ex_le_const
  intro j
  rw [Law.pr_bind]
  apply Law.ex_le_const
  intro s
  rw [Law.pr_map]
  exact (Law.pr_mono _ fun _ h h' => h (I.correct gc hs h')).trans (hr f j s)

/-- All adaptive issuing strategies, with an arbitrary stopping rule. -/
inductive Requests (Q K : Type) : ℕ → Type where
  | stop {q} : Requests Q K q
  | ask {q} (f : Q) (next : K → Requests Q K q) : Requests Q K (q+1)

def failure (pk : M × U) (r : Str k) : {q : ℕ} → Requests F (Issued l F V) q → ℝ
  | _, .stop => 0
  | _, .ask f next => (I.keygen r f).ex fun sk =>
    if I.KeyGood pk f sk then failure pk r (next sk) else 1

theorem failure_range (pk : M × U) (r : Str k) {q} (A : Requests F (Issued l F V) q) :
    I.failure pk r A ≤ 1 := by
  induction A with
  | stop => simp [failure]
  | ask f next ih =>
    rw [failure]
    apply Law.ex_le_const
    intro sk
    split_ifs
    · exact ih sk
    · exact le_rfl

theorem failure_le {pk : M × U} {r : Str k} {η : ℝ} (hn : 0 ≤ η)
    (hk : ∀ f, (I.keygen r f).pr (fun sk => ¬I.KeyGood pk f sk) ≤ η)
    {q} (A : Requests F (Issued l F V) q) : I.failure pk r A ≤ q * η := by
  induction A with
  | stop => simp [failure]; positivity
  | @ask q f next ih =>
    rw [failure, Nat.cast_succ, add_mul, one_mul]
    apply le_trans _ (add_le_add le_rfl (hk f))
    apply Law.ex_le_add_pr _ (by positivity)
    · intro sk
      split_ifs
      · exact I.failure_range pk r _
      · exact le_rfl
    · intro sk h
      rw [if_pos (not_not.mp h)]
      exact ih sk

/-- A single event accounts for all issued keys, *all* plaintexts, and
*all* encryption tapes, without a union bound over plaintexts or tapes. -/
theorem simultaneous {η : ℝ} (hn : 0 ≤ η) (gc : I.GarblingCorrect)
    (hs : ∀ m r, (I.packSend m r).pr (fun u => ¬I.SendGood m r u) ≤ η)
    (hr : ∀ f j r s, (I.packRead f j r s).pr (fun v => ¬I.ReadGood f j r s v) ≤ η)
    {q} (A : M × U → Requests F (Issued l F V) q) :
    (I.setup.ex fun z => I.failure z.1 z.2 (A z.1)) ≤ (q+1 : ℝ)*η := by
  simp only [setup, Law.ex_bind, Law.ex_map]
  apply Law.ex_le_const
  intro m
  apply Law.ex_le_const
  intro r
  rw [add_mul, one_mul]
  apply le_trans _ (add_le_add le_rfl (hs m r))
  apply Law.ex_le_add_pr _ (by positivity)
  · exact fun _ => I.failure_range _ _ _
  · intro u h
    exact I.failure_le hn (I.issue_error gc (not_not.mp h) (fun f j s => hr f j r s)) _

end Ingredients
end CompactFE
