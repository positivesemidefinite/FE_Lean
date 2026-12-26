module
public import FE.DirectDescription
public import FE.Widths
public import FE.SharedPrint
@[expose] public section
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CompactFE.Dynamic
open Complexity Cryptography Small Machine ThreeXors.Paper Construction
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2100000
variable {α : Type} {e : α → Complexity.Tree} {l t m : α → ℕ} {κ c₀ a₀ z : ℕ}
    {X Y : α → Type} [∀ i, Coded (X i)] [∀ i, Nonempty (X i)]
    [∀ i, Coded (Y i)] [∀ i, Bits (Y i)] [∀ i, Coded (Idx (Y i))]
    [∀ i, AddCommGroup (Y i)] [∀ i, LinearBits (Y i)]
    {f : ∀ i, X i → Str (l i) → Y i}

theorem direct_parameters (s : Setting κ c₀) (a₀ : ℕ) (hl : PTime e l) (ht : PTime e t)
    (hm : PTime e m) :
    let P := fun i => parametersFor s (Nat.clog 2 (m i)) (l i) (t i)
    PTime e P ∧ PTime e (fun i => (P i).length a₀) := by
  intro P
  have H : PTime e (fun i => (P i).m) := by
    change PTime e fun i => max (max c₀ (Nat.clog 2 (m i))) (Nat.clog 2 (max (l i) (t i)))
    ptime
  refine ⟨(PTime.const s.W).pair ((PTime.const s.j).pair (H.pair (hl.pair ht))),?_⟩
  have base : PTime e (fun i => 2^(P i).m) := by
    refine PTime.powNat (.const 2) H ?_
    have B : PTime e (fun i => 2^c₀ + (2*m i+2) + (2*max (l i) (t i)+2)) := by ptime
    refine B.pbound.of_le (fun i => ?_)
    change 2^max (max c₀ (Nat.clog 2 (m i))) (Nat.clog 2 (max (l i) (t i))) ≤ _
    have eq (a b : ℕ) : 2^max a b = max (2^a) (2^b) := by
      rcases le_total a b with h|h
      · rw [max_eq_right h,max_eq_right (Nat.pow_le_pow_right (by decide) h)]
      · rw [max_eq_left h,max_eq_left (Nat.pow_le_pow_right (by decide) h)]
    rw [eq,eq]
    have B1 := binary_room (m i)
    have B2 := binary_room (max (l i) (t i))
    exact max_le (max_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) (B1.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))) (B2.trans (Nat.le_add_left _ _))
  exact (base.powConst (a₀*s.U^2)).congr fun i => by
    change 2^(a₀ * (s.U^2 * (P i).m)) = (2^(P i).m)^(a₀*s.U^2)
    rw [← pow_mul]; ring_nf

structure Direct (e : α → Complexity.Tree) (a₀ : ℕ) (m : α → ℕ)
    (J : ∀ i, Job κ c₀ (f i)) : Prop where
  accuracy : ∀ i, Nat.clog 2 (m i) ≤ (J i).p.m
  arity : ∀ i, (J i).p.l = l i
  params : PTime e (fun i => (J i).p)
  lengths : PTime e (fun i => (J i).p.length a₀)
  compiler : PTime (ext e X) (fun u => (J u.1).compile.code u.2)
  input : PTime (ext e fun i => Str (l i)) (fun u => (J u.1).compile.input u.2)
  output : PTime (ext e fun i => Str (J i).p.t) (fun u => (J u.1).compile.output u.2)
  wires : ∀ i, Wired (J i)

theorem direct_jobs (s : Setting κ c₀) (a₀ : ℕ) (hl : PTime e l) (pos : ∀ i, 0 < l i)
    (hm : PTime e m) (sx : Bounded e X) (sy : PSpace e Y)
    (hf : PTime (ext (ext e X) fun p => Str (l p.1)) (fun u => f u.1.1 u.1.2 u.2)) :
    ∃ J : ∀ i, Job κ c₀ (f i), Direct e a₀ m J := by
  obtain ⟨t,C,ht,hc,hx,hy,w⟩ := direct_description hl pos sx sy hf
  let P := fun i => parametersFor s (Nat.clog 2 (m i)) (l i) (t i)
  obtain ⟨hp,hlen⟩ := direct_parameters s a₀ hl ht hm
  let J : ∀ i, Job κ c₀ (f i) := fun i => ⟨P i,C i⟩
  refine ⟨J,fun _ => (le_max_right _ _).trans (le_max_left _ _),fun _ => rfl,hp,hlen,hc,?_,hy,?_⟩
  · change PTime (ext e fun i => Str (l i)) (fun u => (C u.1).input u.2)
    simp only [hx,id]
    exact PTime.var
  · intro i
    change IsProj (C i).input ∧ IsProj (C i).output
    rw [hx]
    exact ⟨IsProj.id,w i⟩

end CompactFE.Dynamic
