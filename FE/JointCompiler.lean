module
public import FE.JointItem
public import FE.PrinterBudget
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A choice of the compiler with provably cheap item publication.
The same jobs have projection input and output adapters. -/
noncomputable section
namespace CompactFE.Topology
open Dynamic Target Complexity Cryptography AnyInput Arrays Filter Shared ThreeXors.Paper
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 4200000
variable {κ c₀ a₀ z p a n k d u : ℕ} {I Y : Type} {run : I → Str p → Y}


variable {O : Obf κ c₀ a₀}


theorem compile_joint (hk : 0 < κ) (hu : 0 < u) (ob : ObfuscationWorks κ c₀ a₀ z O) :
    ∀ᶠ a : ℕ in atTop, ∀ {p : ℕ} {I Y : Type} [Bits Y] {run : I → Str p → Y} (F : Program run),
    0 < p → p ≤ 2*a → F.n + querySize F.f ≤ 2^a →
    ∃ E : Extension κ c₀ run, Realizes E F u a ∧ E.PerItem O (2*a) ∧
      (∀ j, Wired (E.jobs j)) ∧ (IsProj F.read → IsProj E.read) := by
  have up : Tendsto (fun a : ℕ => 2*a) atTop atTop :=
    tendsto_atTop.2 fun k => by filter_upwards [eventually_ge_atTop k] with a ha using by omega
  have lt : Tendsto (fun a : ℕ => 20*(2*a)) atTop atTop :=
    tendsto_atTop.2 fun k => by filter_upwards [eventually_ge_atTop k] with a ha using by omega
  filter_upwards [parameters hk c₀ u,Extension.local_room u,lt.eventually (Arrays.reserve 1),
    up.eventually (printers ob u)] with a hP hr lim hcost
  intro p I Y _ run F pos hp hn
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
  have active (v i i' e t) : HasCirc (fun w : Live F.f p (longSeed d) × Str p =>
      A.item v (i,i',e,.inr (t,w.1)) w.2) P.t := by
    rw [ht]; exact joint_program F ha hp hn hL hd hu D rfl j v i i' e t
  choose jobs same wire fast using fun v =>
    job_of_joint (run := A.item v) P (hl.symm ▸ pos) (by simp [hl]) hy (gate v) (active v)
  let E : Extension κ c₀ run :=
    ⟨F.n,d,hd,D,(binEquiv p).symm,j,F.f,F.input,F.read,F.correct,F.same,jobs,
      Arrays.size (20*(2*a)),20*(2*a),2*a, fun v => by rw [same]; exact ⟨hsel.2.2.ge,hl.le.trans hp⟩⟩
  have cnt := E.table_counts ha hn hL hA (le_trans (by gcongr) hM)
  have pr : E.PerItem O (2*a) := by
    intro v
    exact hcost (jobs v) (fast v) (by rw [same]; exact hsel) (by rw [same,hl]; exact hp)
      (by rw [same,ht])
  refine ⟨E,?_,pr,wire,id⟩
  refine ⟨rfl,rfl,rfl,rfl,hp,rfl,rfl,rfl,fun v => by change Selected (jobs v).p _; rw [same]; exact hsel,hn,
    fun v => by change (jobs v).p.l = _ ∧ (jobs v).p.t = _; rw [same]; exact ⟨hl,ht⟩,
    E.fail_small (by omega) cnt.1.1 ?_⟩
  exact (show 20*(2*a) ≤ 2*(20*(2*a))+2 by omega).trans lim.1


end CompactFE.Topology
