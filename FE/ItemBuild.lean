module
public import FE.ItemTests
public import FE.RowCost
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Local implementation requirements in terms of actual deterministic
item printers. All statistical and generator costs are proved. -/
noncomputable section
namespace CompactFE.Dynamic.Extension
open Target Concrete Complexity Cryptography Filter Topology Arrays AnyInput Shared
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {κ c₀ a₀ p a u : ℕ} {I Y : Type} {run : I → Str p → Y}
variable (E : Extension κ c₀ run) (O : Obf κ c₀ a₀)

theorem index_le (X : Type) [Bits X] (d : ℕ) :
    Draw.depth X * Draw.splitLen d ≤ Draw.indexWork X d := by
  by_cases hx : len X = 0
  · simp [Draw.depth,Draw.indexWork,hx]
  exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hx)

theorem literal (ha : 44 ≤ a) (hk : Le (longSeed E.d) (a/4)) (count : E.count ≤ 2^(2*a))
    (index : Draw.indexWork (Pke.Garble.Pads (longSeed E.d) (GC.Nodes (E.n+2) E.f.1 E.f.2.1)) E.d ≤ 2^(2*a))
    (h : HasCirc (fun v : Stretch.State E.d => raw E.draw.sampler v.1 v.2) (2^(2*a))) :
    E.LiteralCost (2*a) := by
  let X := Pke.Garble.Pads (longSeed E.d) (GC.Nodes (E.n+2) E.f.1 E.f.2.1)
  have hc := E.draw.indexed_cost X E.j (E.draw.expand_cost _ h)
  intro i t
  apply (literal_cost (E.draw.produce _) E.order E.j E.f _ E.input hc i t).mono
  have C : Le E.count (2*a) := count
  have h₀ : Le (Draw.depth X * Draw.splitLen E.d) (2*a) := (index_le _ _).trans index
  have h₁ : Le (Draw.depth X * (Draw.splitLen E.d * 2^(2*a))) (2*a + 2*a) := by
    rw [← mul_assoc]; exact h₀.mul (Le.pow2 _)
  have h₂ : Le 64 6 := le_rfl
  have h₃ : Le 24 5 := by unfold Le; decide
  have h₄ : Le 1 0 := le_rfl
  exact (C.mul ((h₂.add (h₃.mul hk)).add ((Le.pow2 1).mul ((h₄.add hk).mul h₁)))).mono (by omega)

structure PrintedAt (u a : ℕ) : Prop where
  dimension : E.d = Target.dim u (2*a)
  sampler : E.draw.sampler = Interval.sampler E.pos
  input : p ≤ 2*a
  scale : E.m = Arrays.size (20*(2*a))
  width : E.L ≤ 2*a
  exponent : E.β = 20*(2*a)
  inner : ∀ j, Selected (E.jobs j).p E.β
  topology : E.n + querySize E.f ≤ 2^a
  print : E.PerItem O (2*a)

theorem qualified (u : ℕ) : ∀ᶠ a : ℕ in atTop,
    ∀ {p : ℕ} {I Y : Type} {run : I → Str p → Y} (E : Extension κ c₀ run),
    E.PrintedAt O u a → E.Budget O u (2*a) := by
  filter_upwards [local_room u] with a hr
  intro p I Y run E h
  obtain ⟨ha,hk,ha',hm,hc⟩ := hr
  have L : Le (longSeed E.d) (a/4) := by rw [h.dimension]; exact hk
  have C : HasCirc (fun w : Stretch.State E.d => raw E.draw.sampler w.1 w.2) (2^(2*a)) := by
    rw [h.sampler]
    exact (show ∀ d : ℕ, d = Target.dim u (2*a) → ∀ hd,
      HasCirc (fun w : Stretch.State d => raw (Interval.sampler hd) w.1 w.2) (2^(2*a))
      from by rintro _ rfl; exact hc) _ h.dimension _
  obtain ⟨cnt,tr,pad⟩ := E.table_counts ha h.topology L ha' (le_trans (by gcongr <;> exact h.input) hm)
  refine ⟨h.dimension,?_,h.input,h.scale,h.width,h.exponent,h.inner,cnt,
    E.processing O (by omega) cnt.1 h.print (E.literal ha L cnt.1 pad C),C,tr,pad⟩
  unfold Construction.Accurate
  rw [h.sampler]
  exact Interval.residue_good _

end CompactFE.Dynamic.Extension
