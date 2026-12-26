module
public import FE.Descriptions
public import ThreeXors.Background.Circuits.PlacementOnUniversalTopology
public import ThreeXors.Background.Translation.CircuitsSchemesAndMachines
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A circuit with a data input can be specialized by wiring bits,
even for the explicit description convention of the hint problem. -/
noncomputable section
namespace CompactFE.Small
open Cryptography Complexity ThreeXors.Paper
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2600000
variable {n m t s : ℕ} {X : Type} [Bits X]

theorem place (f : X × Str n → Str m) (cost : HasCirc f t) (size : t + len X ≤ s) (pos : 1 ≤ n) :
    ∃ c : X → Description n s m, IsProj c ∧ ∀ z x, (c z).run x = f (z,x) := by
  letI : Pke.Bits X := ⟨Idx X,bit⟩
  have hc : Pke.HasCirc f t := by
    obtain ⟨l,hl,W,hW,h⟩ := cost
    refine ⟨l,hl,W,?_,h⟩
    clear h hl
    induction hW with
    | start => exact .start
    | gate op _ x y ih => exact .gate op ih x y
  obtain ⟨code,proj,run⟩ := Pke.Kdm.placementStatement f hc size pos
  have w : IsProj code := proj
  refine ⟨fun z => Description.ofString (code z),Description.isProj_ofString.comp w,?_⟩
  intro z x
  rw [← run]
  funext o
  rw [Description.run,← Description.wire_flatten,Description.flatten_ofString]
  exact (ThreeXors.Bridge.wire_eq (s := s) (m := m) (code z) x (n+s+o.val)).symm
end CompactFE.Small
