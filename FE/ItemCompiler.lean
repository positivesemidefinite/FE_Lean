module
public import FE.ItemSize
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Compile each output of a garbling to a common shape and select
the proven subexponential LWE parameters for the entire family. -/
noncomputable section
namespace CompactFE.Topology
open Dynamic Target Complexity Cryptography AnyInput Arrays Filter Shared ThreeXors.Paper
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 4200000
variable {κ c₀ a₀ z p a n k d u : ℕ} {I Y : Type} {run : I → Str p → Y}

structure Program {p : ℕ} {I Y : Type} (run : I → Str p → Y) where
  n : ℕ
  f : Query n
  input : I → Str p → Str n
  wiring : ∀ i, IsProj (input i)
  read : Str f.1 → Y
  correct : ∀ i x, read (f.2.run (input i x)) = run i x
  same : ∀ i i', run i = run i' → ∀ x, f.2.run (input i x) = f.2.run (input i' x)

def programmed (F : Program run) (D : Draw d) (j : Fin (longSeed d)) :=
  circuit (D.produce _) (binEquiv p).symm j F.f (D.indexed _ j) F.input

theorem programmed_cost (F : Program run) (ha : 44 ≤ a) (hp : p ≤ 2*a)
    (hn : F.n + querySize F.f ≤ 2^a)
    (hk : Le (longSeed (dim u (2*a))) (a/4)) (hd : 0 < dim u (2*a))
    (D : Draw (dim u (2*a))) (hs : D.sampler = Interval.sampler hd)
    (j : Fin (longSeed (dim u (2*a)))) (v) (x) :
    HasCirc ((programmed F D j).item v x) (priceAt u (2*a)) := by
  have H : HasCirc (fun w : Stretch.State (dim u (2*a)) => raw D.sampler w.1 w.2)
      (Interval.rawGates (dim u (2*a))) := by
    rw [hs]; exact Interval.raw_cost hd ⟨_,rfl⟩
  have C := D.expand_cost (Str (longSeed (dim u (2*a))) × Str (longSeed (dim u (2*a)))) H
  have B := D.indexed_cost (Pke.Garble.Pads (longSeed (dim u (2*a))) (GC.Nodes (F.n+2) F.f.1 F.f.2.1)) j C
  have dep := depth_le F.f ha hn hk
  apply (item_circuit _ j F.f _ F.input C B F.wiring v x).mono
  apply le_trans _ (Nat.le_add_right _ _ : _ ≤ priceAt u (2*a))
  unfold itemPrice bodyPrice GC.price roots walk searchPrice
  dsimp only [walk,Draw.splitLen]
  gcongr

structure Realizes (E : Extension κ c₀ run) (F : Program run) (u a : ℕ) : Prop where
  shape : E.n = F.n
  gates : querySize E.f = querySize F.f
  dimension : E.d = Target.dim u (2*a)
  sampler : E.draw.sampler = Interval.sampler E.pos
  input : p ≤ 2*a
  scale : E.m = Arrays.size (20*(2*a))
  width : E.L = 2*a
  exponent : E.β = 20*(2*a)
  inner : ∀ j, Selected (E.jobs j).p E.β
  topology : E.n + querySize E.f ≤ 2^a
  parameters : ∀ j, (E.jobs j).p.l = p ∧ (E.jobs j).p.t = priceAt u (2*a)
  fail : E.fail ≤ Job.error (Nat.clog 2 (6*(2*a)))

theorem compile (hk : 0 < κ) (c₀ u : ℕ) : ∀ᶠ a : ℕ in atTop,
    ∀ {p : ℕ} {I Y : Type} {run : I → Str p → Y} (F : Program run),
    0 < p → p ≤ 2*a → F.n + querySize F.f ≤ 2^a →
    ∃ E : Extension κ c₀ run, Realizes E F u a := by
  have lt : Tendsto (fun a : ℕ => 20*(2*a)) atTop atTop :=
    tendsto_atTop.2 fun k => by filter_upwards [eventually_ge_atTop k] with a ha using by omega
  filter_upwards [parameters hk c₀ u,Extension.local_room u,lt.eventually (Arrays.reserve 1)] with a hP hr lim
  intro p I Y run F pos hp hn
  obtain ⟨ha,hL,hA,hM,_⟩ := hr
  obtain ⟨P,hl,ht,hsel⟩ := hP p hp
  let d := dim u (2*a)
  have hd : 0 < d := by unfold d dim; positivity
  let D := Construction.draw hd ⟨_,le_max_left _ _,rfl⟩
  let j : Fin (longSeed d) := ⟨0,by unfold longSeed; have := D.bits; omega⟩
  let A := programmed F D j
  have gate (v) (x) : HasCirc (A.item v x) P.t := by
    rw [ht]; exact programmed_cost F ha hp hn hL hd D rfl j v x
  have hy : len F2 ≤ P.t := by
    rw [len_F2,ht]; unfold priceAt itemPrice; dsimp -failIfUnchanged only; omega
  let jobs (v) : Job κ c₀ (A.item v) :=
    Job.fromSize P (hl.symm ▸ pos) (by simp [hl]) hy (gate v)
  let E : Extension κ c₀ run :=
    ⟨F.n,d,hd,D,(binEquiv p).symm,j,F.f,F.input,F.read,F.correct,F.same,jobs,
      Arrays.size (20*(2*a)),20*(2*a),2*a, fun _ => ⟨hsel.2.2.ge,hl.le.trans hp⟩⟩
  have cnt := E.table_counts ha hn hL hA (le_trans (by gcongr) hM)
  refine ⟨E,rfl,rfl,rfl,rfl,hp,rfl,rfl,rfl,fun _ => hsel,hn,fun _ => ⟨hl,ht⟩,
    E.fail_small (by omega) cnt.1.1 ?_⟩
  exact (show 20*(2*a) ≤ 2*(20*(2*a))+2 by omega).trans lim.1

theorem Realizes.printed {E : Extension κ c₀ run} {F : Program run} {O : Obf κ c₀ a₀}
    (h : Realizes E F u a) (pr : E.PerItem O (2*a)) : E.PrintedAt O u a :=
  ⟨h.dimension,h.sampler,h.input,h.scale,h.width.le,h.exponent,h.inner,h.topology,pr⟩

end CompactFE.Topology
