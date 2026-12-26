module
public import FE.SendTest
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! No exponent depends on the circuit, public key, random tape or
identifiers. The advice strings and all controller widths are bounded
in terms of the unary security parameter at each fixed clock. -/
noncomputable section
namespace CompactFE

theorem Testable.mono {X : Type} [Complexity.Bits X] {f : X → ℝ} {a b : ℕ}
    (h : Testable a f) (le : a ≤ b) : Testable b f := by
  obtain ⟨D,H⟩ := h
  exact ⟨D.map (fun d => ⟨d.val,d.property.mono le⟩),H⟩

namespace Dynamic.Construction
open Target Complexity Cryptography Machine Programs Concrete Filter
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1500000
variable {κ c₀ a₀ u : ℕ} {sel : Bool} {ρ : ℝ}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)
variable {α : Type} {p : α → Index} {q w : α → ℕ} {c : ℕ}

theorem advice_base (h : D.Narrow O) (clock : ∀ i, q i = ((p i).1+2)^c)
    (hn : ∀ i, (p i).2 ≤ q i) (hw : ∀ i, w i ≤ q i) (bit : α → Bool) :
    PSize (fun i => enc (p i).1)
      (fun i => (p i,q i,w i,(D.family O).width (p i),bit i)) := by
  obtain ⟨d,hd⟩ := h.2
  let e := fun i => enc (p i).1
  have l : PTime e (fun i => (p i).1) := PTree.self
  have Q : PBound e q := ((l.pbound.add (.const 2)).pow c).of_le (fun i => (clock i).le)
  have N : PBound e (fun i => (p i).2) := Q.of_le hn
  have W : PBound e w := Q.of_le hw
  have U : PBound e (fun i => (D.family O).width (p i)) :=
    (((l.pbound.add N).add (.const 2)).pow d).of_le fun i => (hd (p i)).trans (by
      unfold allowance size
      split <;> gcongr; omega)
  have B : PSize e bit := (Bounded.const Bool).psize bit
  exact (l.size.pair N.size_enc_nat).pair
    (Q.size_enc_nat.pair (W.size_enc_nat.pair (U.size_enc_nat.pair B)))

theorem advice_data {e : α → Complexity.Tree} (hp : PTime e p) (hq : PTime e q)
    (m : ∀ i, PublicMatrix (shortDim u (p i))) (r : ∀ i, Str (k u sel (p i)))
    (t : ∀ i, Str (b u (p i))) (J : ∀ i, IDs (q i) (p i).1) :
    PSize e (fun i => (m i,r i,t i,J i)) := by
  obtain ⟨S,L⟩ := dims hp u sel
  have M : Bounded e (fun i => PublicMatrix (shortDim u (p i))) :=
    .pi (.fin (Machine.count S)) (.pi (.fin S.weaken)
      (Listed.zmod (modulus_time S).weaken.weaken).bounded)
  have R := PSpace.cube (Machine.long L)
  have T := PSpace.cube ((PTime.const 2).mulNat (Machine.short S))
  have A := PSpace.arrow (.fin hq) (PSpace.cube hp.fst)
  exact (M.psize m).pair ((R.bounded.psize r).pair ((T.bounded.psize t).pair (A.bounded.psize J)))

theorem small_test {B : α → ℕ} (h : PBound (fun i => enc (p i).1) B)
    (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) :
    ∀ᶠ l : ℕ in atTop, ∀ i, (p i).1 = l → B i ≤ hardness ρ (shortDim u (p i)) := by
  obtain ⟨d,hd⟩ := h
  have super : Superlog (fun l => level ρ (shortDim u (l,0))) :=
    square_superlog (fun l => (Target.scale hr hr' hu (Nat.clog 2 (l+2))
      (Nat.clog_pos (by decide) (by omega))).1)
  filter_upwards [super (2*d),eventually_ge_atTop 3] with l hl h3
  intro i eq
  subst l
  refine (hd i).trans (le_trans ?_ hl)
  rw [size_enc_nat,pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) d

structure SendCase (u : ℕ) (sel : Bool) (c : ℕ) where
  p : Index
  w : ℕ
  message : p.2 ≤ (p.1+2)^c
  width : w ≤ (p.1+2)^c
  step : Step p.2 w
  gates : HasCirc step ((p.1+2)^c)
  bit : Bool
  m : PublicMatrix (shortDim u p)
  r : Str (k u sel p)
  t : Str (b u p)
  J : IDs ((p.1+2)^c) p.1

theorem send_eventually (h : D.Narrow O) (printer : PPT (D.printReader O))
    (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) (c : ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ n ≤ (l+2)^c, ∀ W ≤ (l+2)^c, ∀ step : Step n W,
    HasCirc step ((l+2)^c) → ∀ bit m r t (J : IDs ((l+2)^c) l),
      Testable (hardness ρ (shortDim u (l,n)))
        (((D.family O).code (l,n)).before (D.controller O (l,n) ((l+2)^c) step) bit m r t J) := by
  let A := SendCase u sel c
  let Q := fun i : A => (i.p.1+2)^c
  let base := fun i : A => enc (i.p,Q i,i.w,(D.family O).width i.p,i.bit)
  let e := fun i : A => Complexity.Tree.node (base i) (enc (i.m,i.r,i.t,i.J))
  have p0 : PTime base (fun i => i.p) := PTree.self.fst
  have q0 : PTime base Q := PTree.self.snd.fst
  have S := advice_data (u := u) (sel := sel) p0 q0 SendCase.m SendCase.r SendCase.t SendCase.J
  have P : PBound base (fun i => (e i).size) := (PBound.size.add S).add (.const 1)
  have H := D.advice_base O (p := SendCase.p) (w := SendCase.w) (q := Q)
    h (c := c) (fun _ => rfl) SendCase.message SendCase.width SendCase.bit
  have hp : PTime e (fun i => i.p) := PTree.self.fst.fst
  have hq : PTime e Q := PTree.self.fst.snd.fst
  have hw : PTime e (fun i => i.w) := PTree.self.fst.snd.snd.fst
  have hv : PTime e (fun i => (D.family O).width i.p) := PTree.self.fst.snd.snd.snd.fst
  have hb : PTime e (fun i => i.bit) := PTree.self.fst.snd.snd.snd.snd
  have hd : PTime e (fun i => (i.m,i.r,i.t,i.J)) := PTree.self.snd
  obtain ⟨B,hB,tests⟩ := D.send_test O (step := SendCase.step) (m := SendCase.m) (r := SendCase.r)
    (t := SendCase.t) (J := SendCase.J) (bit := SendCase.bit) h.1.samplers printer hp hq hw
    hv hd.fst hd.snd.fst hd.snd.snd.fst hd.snd.snd.snd hb SendCase.gates
  have final : PBound (fun i : A => enc i.p.1) B := (hB.pull_of_size id P).pull_of_size id H
  filter_upwards [small_test (p := SendCase.p) final hr hr' hu] with l hl
  intro n hn w hw step hs bit m r t J
  let i : A := ⟨(l,n),w,hn,hw,step,hs,bit,m,r,t,J⟩
  exact (tests i).mono (hl i rfl)

end Dynamic.Construction
end CompactFE
