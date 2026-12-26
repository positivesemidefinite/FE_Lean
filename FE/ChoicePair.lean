module
public import FE.ChoiceFromFilling
public import FE.FallbackTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Machine Programs AnyInput Topology ThreeXors.Paper Filter Shared
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {κ c₀ a₀ z u t : ℕ} {sel : Bool} {ρ : ℝ} {O : Obf κ c₀ a₀}
variable {G : Topology.Generator u} {α : Type} {e : α → Complexity.Tree} {p : α → Index}


def base (s : Setting κ c₀) (u : ℕ) (sel : Bool) : Construction κ c₀ u sel :=
  ⟨shortDraw u,longDraw u sel,
    fun i => .direct (finiteJob s (scale u i) (shortDraw u i).bits (body u sel i).seed).choose,
    fun i f => .direct (finiteJob s (scale u i) (Nat.mul_pos (by decide : 0 < 2)
      (shortDraw u i).bits) ((body u sel i).reader f)).choose⟩

theorem sender_choice (s : Setting κ c₀) (sel : Bool) (above : Above G O t)
    (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) (hp : PTime e p) :
    ∃ M : ∀ i, Method κ c₀ (body u sel (p i)).seed, Topology.Choice e O u p M := by
  let D := base s u sel
  have H : D.Samplers := ⟨fun _ => rfl,fun _ => rfl⟩
  obtain ⟨S,L⟩ := dims hp u sel
  have M : PSpace e fun i => MatrixBits (shortDim u (p i)) :=
    .arrow (.fin (Machine.count S)) (.arrow (.fin S) (.cube (Machine.bits S)))
  have K := PSpace.cube (Machine.long L)
  have X : PSpace e fun i => PublicWires u sel (p i) :=
    .prod (.const F2) (.prod M (.prod K (.prod (branch_space hp u sel) (.cube (Machine.short S)))))
  refine with_filling above hr hr' hu hp (Machine.short S) (D.sender_topology H hp)
    (D.direct_sender s a₀ H hp) (fun i => (shortDraw u _).bits) (fun i => ?_) X ?_
  · change a u (p i) ≤ 2*a u (p i)
    omega
  · refine fill_public_time hp.weaken.weaken ?_ PTime.var
    exact PTree.self.fst.snd

theorem reader_choice (s : Setting κ c₀) (sel : Bool) (above : Above G O t)
    (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) (hp : PTime e p)
    {f : ∀ i, Query (p i).2} (hf : PTime e f) :
    ∃ M : ∀ i, Method κ c₀ ((body u sel (p i)).reader (f i)), Topology.Choice e O u p M := by
  let D := base s u sel
  have H : D.Samplers := ⟨fun _ => rfl,fun _ => rfl⟩
  obtain ⟨S,L⟩ := dims hp u sel
  have Y := body_space hp hf u sel
  have K := PSpace.cube (Machine.long L)
  have B := branch_space hp u sel
  have X : PSpace e fun i => SecretWires u sel (p i) (f i) :=
    .prod (.const F2) (.prod (.cube hp.fst) (.prod (.prod K K)
      (.prod (.prod B (.prod B Y)) (.cube ((PTime.const 2).mulNat (Machine.short S))))))
  refine with_filling above hr hr' hu hp ((PTime.const 2).mulNat (Machine.short S))
    (D.reader_topology H hp hf) (D.direct_reader s a₀ H hp hf)
    (fun i => Nat.mul_pos (by decide) (shortDraw u _).bits) (fun _ => le_rfl) X ?_
  refine fill_secret_time hp.weaken.weaken hf.weaken.weaken ?_ PTime.var
  exact PTree.self.fst.snd

end CompactFE.Dynamic.Construction
