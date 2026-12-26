module
public import FE.OrderedJob
public import FE.ParametersTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! An expanded method with uniformly generated ordinary descriptions.
The other branches retain the joint specialization bound. -/
noncomputable section
namespace CompactFE.Topology
open Dynamic Target Complexity Cryptography AnyInput Arrays Filter Shared ThreeXors.Paper Machine Small
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {κ c₀ a₀ z p a n k d u : ℕ} {I Y : Type} {run : I → Str p → Y}


theorem generator (u : ℕ) : Nonempty (Generator u) := by
  have B : PTime (Local.Input.view (u := u)) (fun i => i.b) := PTree.self.fst
  obtain ⟨hy,g,hg,H⟩ := Local.Input.enough u (fun i => priceAt u i.b)
    (price_time u B (fun i => i.pos.trans_le i.fits)) (fun _ => Nat.le_add_left _ _)
  exact ⟨g,hg,hy,H⟩

variable {O : Obf κ c₀ a₀}
structure Generated (G : Generator u) (O : Obf κ c₀ a₀) (a : ℕ) (E : Extension κ c₀ run)
    (F : Program run) : Prop where
  size : Realizes E F u a
  cost : E.PerItem O (2*a)
  ports : ∀ j, Ports (E.jobs j)
  gates : enc E.f = enc F.f
  proj : ∀ i, IsProj (E.input i)
  fill : ∀ i t, enc (E.input i t) = enc (F.input i t)
  read : ∀ y, ∃ t, enc y = enc t ∧ E.read y = F.read t
  first : E.j.val = 0
  printed : ∀ v i r, ∃ s : Local.Input u, s.view = enc (2*a,p,
    Local.length (longSeed E.d) (GC.Nodes (E.n+2) E.f.1 E.f.2.1),E.j,
    Local.piece E.f (Local.port (proj i)) r v) ∧
    enc ((E.jobs v).compile.code (i,i,0,.inl r)) = enc (G.code s)

theorem generated (G : Generator u) (hk : 0 < κ) (hu : 0 < u) (ob : ObfuscationWorks κ c₀ a₀ z O) :
    ∀ᶠ a : ℕ in atTop, ∀ {p : ℕ} {I Y : Type} {run : I → Str p → Y} (F : Program run),
    0 < p → p ≤ 2*a → F.n + querySize F.f ≤ 2^a →
    ∃ E : Extension κ c₀ run, Generated G O a E F := by
  have up : Tendsto (fun a : ℕ => 2*a) atTop atTop :=
    tendsto_atTop.2 fun k => by filter_upwards [eventually_ge_atTop k] with a ha using by omega
  have lt : Tendsto (fun a : ℕ => 20*(2*a)) atTop atTop :=
    tendsto_atTop.2 fun k => by filter_upwards [eventually_ge_atTop k] with a ha using by omega
  filter_upwards [parameters hk c₀ u,Extension.local_room u,lt.eventually (Arrays.reserve 1),
    up.eventually (printers ob u)] with a hP hr lim hcost
  intro p I Y run F pos hp hn
  obtain ⟨ha,hL,hA,hM,_⟩ := hr
  obtain ⟨P,hl,ht,hsel⟩ := hP p hp
  let d := dim u (2*a)
  have hd : 0 < d := by unfold d dim; positivity
  let D := Construction.draw hd ⟨_,le_max_left _ _,rfl⟩
  let j : Fin (longSeed d) := ⟨0,by unfold longSeed; have := D.bits; omega⟩
  let A := programmed F D j
  have gate (v) (x) : HasCirc (A.item v x) (priceAt u (2*a)) := by
    exact programmed_cost F ha hp hn hL hd D rfl j v x
  have hy : len F2 ≤ priceAt u (2*a) := by
    rw [len_F2]; unfold priceAt itemPrice; dsimp -failIfUnchanged only; omega
  have active (v i i' e t) : HasCirc (fun w : Live F.f p (longSeed d) × Str p =>
      A.item v (i,i',e,.inr (t,w.1)) w.2) (priceAt u (2*a)) := by
    exact joint_program F ha hp hn hL hd hu D rfl j v i i' e t
  let data (v : Idx (Message F.f (longSeed d))) (i : I)
      (r : Root (Idx (TapeFor F.f (longSeed d))) (longSeed d)) : Local.Input u :=
    ⟨2*a,p,_,pos,hp,depth_le F.f ha hn hL,D,hd,rfl,j,Local.piece F.f (Local.port (F.wiring i)) r v⟩
  have good (v i r) : (G.code (data v i r)).run = fun x => (ordered hy).write
      (A.item v (i,i,0,.inl r) ((ordered (X := Str p) (l := p) (by simp)).read x)) := by
    funext x
    exact (G.good (data v i r) x).trans (congrArg (ordered hy).write
      (Local.correct D j _ F.f F.input i (F.wiring i) r v))
  choose jobs same wire fast coded using fun v =>
    ordered_job (f := A.item v) P pos hl ht hy (gate v) (active v)
      (fun i r => G.code (data v i r)) (good v)
  let E : Extension κ c₀ run :=
    ⟨F.n,d,hd,D,(binEquiv p).symm,j,F.f,F.input,F.read,F.correct,F.same,jobs,
      Arrays.size (20*(2*a)),20*(2*a),2*a, fun v => by rw [same]; exact ⟨hsel.2.2.ge,hl.le.trans hp⟩⟩
  have cnt := E.table_counts ha hn hL hA (le_trans (by gcongr) hM)
  have pr : E.PerItem O (2*a) := by
    intro v
    exact hcost (jobs v) (fast v) (by rw [same]; exact hsel) (by rw [same,hl]; exact hp)
      (by rw [same,ht])
  refine ⟨E,?_,pr,wire,rfl,F.wiring,fun _ _ => rfl,fun y => ⟨y,rfl,rfl⟩,rfl,
    fun v i r => ⟨data v i r,rfl,coded v i r⟩⟩
  refine ⟨rfl,rfl,rfl,rfl,hp,rfl,rfl,rfl,fun v => by change Selected (jobs v).p _; rw [same]; exact hsel,hn,
    fun v => by change (jobs v).p.l = _ ∧ (jobs v).p.t = _; rw [same]; exact ⟨hl,ht⟩,
    E.fail_small (by omega) cnt.1.1 ?_⟩
  exact (show 20*(2*a) ≤ 2*(20*(2*a))+2 by omega).trans lim.1


end CompactFE.Topology
