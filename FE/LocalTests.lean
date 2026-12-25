module
public import FE.Selective
@[expose] public section


/-! Continuation tests on data whose number of wires depends on the
current request. Only the bit representation at that request is tested. -/
noncomputable section
namespace CompactFE.Local
open Complexity Cryptography Dialogue
open scoped Classical
variable {F K X Z Y : Type} {q S : ℕ} {ε : ℝ}

abbrev Tests (F X : Type) := F → (X → ℝ) → Prop

def On (T : Tests F X) (ε : ℝ) (f : F) (μ ν : Law X) :=
  ∀ c, T f c → |μ.ex c - ν.ex c| ≤ ε

theorem on_map {Z : Type} [Bits Z] {f : F} {T : Tests F X} {pack : Z → X}
    {μ ν : Law Z} (h : Indist S ε μ ν)
    (test : ∀ c, T f c → Testable S (fun z => c (pack z))) :
    On T ε f (μ.map pack) (ν.map pack) :=
  fun c hc => (test c hc).bound h

theorem on_bind {f : F} {T : Tests F X} (μ : Law Z) {g h : Z → Law X}
    (small : ∀ z, On T ε f (g z) (h z)) :
    On T ε f (μ.bind g) (μ.bind h) :=
  fun c hc => μ.abs_ex_sub_le_const fun z => small z c hc

def FitsAt (T : Tests F X) : {q : ℕ} → Dialogue F K q →
    (Fin q → F → X → Law K) → (Fin q → F → Law X) → Prop
  | _, .halt _, _, _ => True
  | _+1, .ask f next, post, orig =>
    T f (fun x => (post 0 f x).ex fun k => (next k).score
      (fun i g => (orig i.succ g).bind (post i.succ g))) ∧
    ∀ k, FitsAt T (next k) (fun i => post i.succ) (fun i => orig i.succ)

theorem exchangeAt {T : Tests F X} (A : Dialogue F K q)
    (post : Fin q → F → X → Law K) (orig alt : Fin q → F → Law X)
    (nonneg : 0 ≤ ε) (small : FitsAt T A post orig)
    (each : ∀ i f, On T ε f (orig i f) (alt i f)) :
    |A.score (fun i f => (orig i f).bind (post i f)) -
     A.score (fun i f => (alt i f).bind (post i f))| ≤ q*ε := by
  induction A with
  | halt => simp [score]; positivity
  | @ask q f next ih =>
    rw [score, score, Nat.cast_succ, add_mul, one_mul, add_comm _ ε]
    refine (abs_sub_le _ _ _).trans (add_le_add (each 0 f _ small.1) ?_)
    apply Law.abs_ex_sub_le_const
    intro x
    apply Law.abs_ex_sub_le_const
    intro k
    exact ih k _ _ _ (small.2 k) (fun i => each i.succ)

open Literals
variable {n k l Q : ℕ} {T : Type} {δ : ℝ}
theorem privacyAt (P : Mask k l) (j : Fin Q → Str l)
    (A : Active n k → Dialogue F K Q)
    (garble : F → Law (Literal n k T))
    (post : Fin Q → F → Literal n k T → Law K)
    {G : Tests F (T × Active n k)}
    (x : Str n) (eval : F → Str n → Y) (sim : F → Y → Law (T × Active n k))
    (unseen : Pseudorandom (law (hidden (n := n) P j)) S ε)
    (gc : ∀ f, On G δ f (selected garble x f) (sim f (eval f x)))
    (d0 : 0 ≤ δ)
    (test : ∀ v, Testable S (fun p => rows P j A garble post x v (transpose p)))
    (tests : ∀ v, FitsAt G (A v) (release P j post v) (fun _ => selected garble x)) :
    |actual P j A garble post x - ideal P j A post sim (fun f => eval f x)| ≤ ε + Q*δ := by
  rw [change_coordinates,ideal]
  apply Law.abs_ex_sub_le_const
  intro v
  refine (abs_sub_le _ _ _).trans (add_le_add ((test v).bound unseen) ?_)
  rw [erase]
  exact exchangeAt (A v) (release P j post v) (fun _ => selected garble x)
    (fun _ f => sim f (eval f x)) d0 (tests v) (fun _ f => gc f)

end CompactFE.Local
