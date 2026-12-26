module
public import FE.TagLaw
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The tag test meets the short-scale hardness budget, uniformly over
controllers. Input conversion uses a projection of exactly the public
residue wires, so the circuit acts on the prescribed LWE bit space. -/
noncomputable section
namespace CompactFE
open Complexity Cryptography

theorem Testable.proj {X Y : Type} [Bits X] [Bits Y] {s : ℕ} {f : Y → ℝ} {g : X → Y}
    (h : Testable s f) (p : IsProj g) : Testable s (fun x => f (g x)) := by
  obtain ⟨D,H⟩ := h
  exact ⟨D.map (fun d => ⟨_,d.property.comp_proj p⟩),fun x => H (g x)⟩

namespace Machine
abbrev MatrixBits (d : ℕ) := Fin (samples d) → Fin d → Str (ell d)
def packMatrix (d : ℕ) (m : PublicMatrix d) : MatrixBits d := fun i j => binary (m i j)
def unpackMatrix (d : ℕ) (m : MatrixBits d) : PublicMatrix d := fun i j => readResidue d (m i j)

theorem pack_proj (d : ℕ) : IsProj (packMatrix d) := by
  rintro ⟨i,j,k,_⟩
  let t : Fin (Nat.clog 2 (modulus d)) := ⟨k.val, by rw [modulus,Nat.clog_pow _ _ (by decide)]; exact k.isLt⟩
  exact Or.inl ⟨⟨i,j,t⟩,rfl⟩

@[simp] theorem unpack_pack (d : ℕ) (m : PublicMatrix d) : unpackMatrix d (packMatrix d m) = m := by
  funext i j
  exact (Equiv.ofBijective _ (binary_bijective d)).symm_apply_apply _

theorem unpack_time {α : Type} {e : α → Complexity.Tree} {d : α → ℕ}
    (h : PTime e d) {m : ∀ i, MatrixBits (d i)} (hm : PTime e m) :
    PTime e fun i => unpackMatrix (d i) (m i) := by
  unfold unpackMatrix
  exact PTime.lam (.fin (count h)) (PTime.lam (.fin h.weaken)
    (residue_time h.weaken.weaken hm.unlam.unlam))
end Machine

namespace Dynamic.Construction
open Target Machine Programs PairMachine Concrete Filter
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1500000
variable {κ c₀ a₀ u : ℕ} {sel : Bool} {ρ : ℝ}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)
variable {α : Type} {e : α → Complexity.Tree} {p : α → Index} {q w : α → ℕ}
    {step : ∀ i, Step (p i).2 (w i)} {bit : α → Bool}

theorem tag_test (h : D.Samplers) (printer : PPT (D.printReader O)) (pub : PPT (D.printPublic O))
    (hp : PTime e p) (hq : PTime e q) (hw : PTime e w) (hb : PTime e bit)
    (hstep : ∀ i, HasCirc (step i) (q i)) :
    ∃ B, PBound e B ∧ ∀ i, Testable (B i) (((D.family O).code (p i)).direct
      (D.controller O (p i) (q i) (step i)) (bit i) (q i)) := by
  obtain ⟨d,hd,he,H⟩ := step_advice hp.snd hw hq.pbound hstep
  have P := hp.pull id he
  have S := (dims P u sel).1
  let X := fun i => MatrixBits (shortDim u (p i)) × Str (b u (p i))
  have spc : PSpace d X := .prod
    (.arrow (.fin (Machine.count S)) (.arrow (.fin S) (.cube (Machine.bits S))))
    (.cube ((PTime.const 2).mulNat (Machine.short S)))
  have var : PTime (ext d X) (fun z => z.2) := PTime.var
  let μ := fun i (z : X i) => D.directLaw O (p i) (q i) (step i) (bit i)
    (unpackMatrix (shortDim u (p i)) z.1) z.2
  have draw : Sample (ext d X) (fun z => μ z.1 z.2) :=
    D.directLaw_time O h printer pub P.weaken (hq.pull id he).weaken (hw.pull id he).weaken
      (unpack_time S.weaken var.fst) var.snd (hb.pull id he).weaken (extend_step H)
  obtain ⟨c,C⟩ := samplable_tests (μ := μ) spc draw
  refine ⟨_,(hd.add (.const 1)).pow c,fun i => ?_⟩
  let G := fun z : PublicMatrix (shortDim u (p i)) × Str (b u (p i)) =>
    (packMatrix _ z.1,z.2)
  have g : IsProj G := ((pack_proj _).comp IsProj.id.fst).prodMk IsProj.id.snd
  have test := (C i).proj g
  simpa only [μ,G,unpack_pack,directLaw_eq] using test

theorem tag_eventually (h : D.Narrow O) (printer : PPT (D.printReader O)) (pub : PPT (D.printPublic O))
    (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) (c : ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ n ≤ (l+2)^c, ∀ W ≤ (l+2)^c, ∀ step : Step n W,
    HasCirc step ((l+2)^c) → ∀ bit, Testable (hardness ρ (shortDim u (l,n)))
      (((D.family O).code (l,n)).direct (D.controller O (l,n) ((l+2)^c) step) bit ((l+2)^c)) := by
  let A := SendCase u sel c
  let Q := fun i : A => (i.p.1+2)^c
  let e := fun i : A => enc (i.p,Q i,i.w,(D.family O).width i.p,i.bit)
  have H := D.advice_base O (p := SendCase.p) (w := SendCase.w) (q := Q)
    h (c := c) (fun _ => rfl) SendCase.message SendCase.width SendCase.bit
  have hp : PTime e (fun i => i.p) := PTree.self.fst
  have hq : PTime e Q := PTree.self.snd.fst
  have hw : PTime e (fun i => i.w) := PTree.self.snd.snd.fst
  have hb : PTime e (fun i => i.bit) := PTree.self.snd.snd.snd.snd
  obtain ⟨B,hB,tests⟩ := D.tag_test O (step := SendCase.step) h.1.samplers printer pub hp hq hw hb SendCase.gates
  have final : PBound (fun i : A => enc i.p.1) B := hB.pull_of_size id H
  filter_upwards [small_test (p := SendCase.p) final hr hr' hu] with l hl
  intro n hn w hw st hs bit
  let i : A := ⟨(l,n),w,hn,hw,st,hs,bit,0,0,0,0⟩
  exact (tests i).mono (hl i rfl)

end Dynamic.Construction
end CompactFE
