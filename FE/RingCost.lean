module
public import FE.Common
public import Shared.Cryptography.Spaces
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A truth table here is only for one binary operation on two
residues. Its size is polynomial in q, including the output bits. -/
noncomputable section
namespace CompactFE.Binary
open Cryptography Complexity
open scoped Classical
set_option maxHeartbeats 2400000
variable {q d p : ℕ} [NeZero q] {X : Type} [Bits X]

def gate (q : ℕ) := q*q*(4*Nat.clog 2 q)
theorem pair_cost (op : ZMod q → ZMod q → ZMod q) :
    HasCirc (fun z : ZMod q × ZMod q => op z.1 z.2) (gate q) := by
  apply (HasCirc.table _).mono
  have he : len (ZMod q) = Nat.clog 2 q := by
    change Nat.card (Fin (Nat.clog 2 q)) = _
    rw [Nat.card_fin]
  rw [Fintype.card_prod,ZMod.card,len_prod,he,gate]
  apply Nat.mul_le_mul_left; omega

theorem unary (v : X → ZMod q) (h : IsProj v) (op : ZMod q → ZMod q) :
    HasCirc (fun x => op (v x)) (gate q) :=
  (pair_cost (fun x _ => op x)).comp_proj (h.prodMk h)

theorem sum_cost {ι : Type} (T : Finset ι) (g : ι → X → ZMod q)
    (h : ∀ i, HasCirc (g i) (gate q)) :
    HasCirc (fun x => ∑ i ∈ T, g i x) (T.card*(2*gate q)) := by
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (IsProj.const _).hasCirc
  | @insert i T hi ih =>
    simp only [Finset.sum_insert hi,Finset.card_insert_of_notMem hi]
    apply ((pair_cost (·+·)).comp₂ (h i) ih).mono
    exact le_of_eq (by ring)

theorem pick_cost (k : Str p) (v : X → Vec q p) (h : IsProj v) :
    HasCirc (fun x => pick k (v x)) (p*(2*gate q)) := by
  have hh (i : Fin p) : HasCirc (fun x => if k i = 1 then v x i else 0) (gate q) := by
    by_cases b : k i = 1
    · simp only [b,if_true]; exact ((IsProj.apply i).comp h).hasCirc
    · simp only [b,if_false]; exact (IsProj.const _).hasCirc
  simpa only [Finset.card_univ,Fintype.card_fin] using!
    sum_cost Finset.univ (fun i x => if k i = 1 then v x i else 0) hh

def dot (a : Vec q d) (s : Vec q d) : ZMod q := ∑ i, a i * s i
def image (A : Rows q p d) (s : Vec q d) : Vec q p := fun i => dot (A i) s
def work (q p d : ℕ) := p*(gate q + d*(2*gate q))

theorem image_cost (s : Vec q d) (e : Vec q p) :
    HasCirc (fun A : Rows q p d => image A s + e) (work q p d) := by
  unfold work; conv_rhs => rw [← Fintype.card_fin p]
  apply HasCirc.pi_const
  intro i
  have each (j : Fin d) : HasCirc (fun A : Rows q p d => A i j * s j) (gate q) :=
    unary (fun A : Rows q p d => A i j) (by fun_prop) (· * s j)
  have hc := sum_cost Finset.univ (fun j (A : Rows q p d) => A i j * s j) each
  rw [Finset.card_univ,Fintype.card_fin] at hc
  exact ((pair_cost (·+·)).comp ((hc.prodMk ((IsProj.const (e i)).hasCirc (s := 0))))).mono (by omega)

def extra (q p : ℕ) := p * gate q + (gate q + p*(2*gate q))

theorem first_cost (μ : Law (ZMod q)) (k : Str p) : Computed (first μ k) (extra q p) := by
  let h := fun (z : Vec q p × ZMod q) w => mix k w z.1 z.2
  apply Computed.fixed ((noise μ p).prod μ) h
  intro z
  have hc : HasCirc (fun w : Vec q p => w + z.1) (p*gate q) := by
    conv_rhs => rw [← Fintype.card_fin p]
    exact HasCirc.pi_const fun i => unary (fun w : Vec q p => w i) (IsProj.apply i) (· + z.1 i)
  let a := ∑ i, if k i = 1 then (0 : ZMod q) else z.1 i
  have hm := (pair_cost (fun u _ => u+a+z.2)).comp
    ((pick_cost k (id : Vec q p → Vec q p) IsProj.id).prodMk ((IsProj.const a).hasCirc (s := 0)))
  exact hc.prodMk hm

theorem shift_cost (μ : Law (ZMod q)) :
    Computed (shift (p := p) μ) (extra q p) := by
  apply Computed.fixed (noise μ p) (fun e (z : Row q p) => z + (e,∑ i,e i))
  intro e
  have hc : HasCirc (fun z : Row q p => z.1 + e) (p*gate q) := by
    conv_rhs => rw [← Fintype.card_fin p]
    exact HasCirc.pi_const fun i => unary (fun z : Row q p => z.1 i) (by fun_prop) (· + e i)
  exact (hc.prodMk (unary (fun z : Row q p => z.2) IsProj.id.snd (· + ∑ i,e i))).mono
    (by unfold extra; omega)
end CompactFE.Binary
