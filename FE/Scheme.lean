module
public import FE.Statement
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




namespace Ingredients
variable (I : Ingredients n a b k l F Y M T U V)

def send (m : M) (r : Str k) (σ : Str a) := outer (I.R r (I.tag m σ))

def literal (j : Str l) (w : Bundle n k) (g : Literal n k T) : Literal n k T :=
  (g.1, wrap I.P j w g.2)

def read (f : F) (j : Str l) (r s : Str k) (t : Str b) : Literal n k T :=
  I.literal j (I.R r t) (I.garble f s t)






def GarblingCorrect : Prop :=
  ∀ f s t x, let g := I.garble f s t
             I.decode f g.1 (chooseRows g.2 x) = I.eval f x

def SendGood (m : M) (r : Str k) (u : U) : Prop := ∀ σ, I.sendEval u σ = I.send m r σ

def ReadGood (f : F) (j : Str l) (r s : Str k) (v : V) : Prop :=
  ∀ t, I.readEval f v t = I.read f j r s t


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
