module
public import FE.RingCost
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Two comparisons with the same decision-LWE distribution. Dropping
one coordinate gives the first comparison. Splitting it off as an
extra column gives the second comparison. -/
noncomputable section
namespace CompactFE.Binary
open Cryptography Complexity
open scoped Classical
set_option maxHeartbeats 2700000
variable {q d p S H : ℕ} [NeZero q] {ε : ℝ} (μ : Law (ZMod q))
abbrev Aug (q p d : ℕ) := Rows q p d × Vec q d

def small (A : Rows q p d) := (unif (Vec q d)).bind fun s => plain μ (image A s)
def large (P : Aug q p d) :=
  (unif (Vec q d)).bind fun s => full μ (image P.1 s) (dot P.2 s)

def cut {X : Type} (x : Fin (p+1) → X) : (Fin p → X) × X := (fun i => x i.succ,x 0)
theorem cut_uniform (X : Type) [Finite X] [Nonempty X] :
    law (cut (p := p) (X := X)) = unif _ := by
  let e := (Fin.consEquiv fun _ : Fin (p+1) => X).symm.trans (Equiv.prodComm _ _)
  exact law_bijective e.bijective

theorem cut_small (A : Rows q (p+1) d) : (small μ A).map cut = large μ (cut A) := by
  unfold small plain noise Law.iid large full
  rw [Law.bind_map]
  apply Law.bind_congr
  intro s
  rw [Law.pi_finCons,Law.bind_map,Law.bind_map]
  simp only [Law.map_map]
  conv_lhs => unfold Law.map; rw [Law.bind_comm]
  apply Law.bind_congr
  intro f
  apply Law.map_congr
  intro g
  apply Prod.ext
  · funext i; simp [cut,image]
  · simp [cut,image]

theorem many_lwe (J : Type) [Fintype J] (h : (lwe q d p μ).DecisionHard H ε)
    (room : S + Fintype.card J * work q p d ≤ H) :
    Indist S (Fintype.card J*ε) (copies J (unif (Rows q p d)) (small μ)) (unif _) := by
  let F := fun (w : Vec q d × Vec q p) (A : Rows q p d) => image A w.1 + w.2
  have hc : Computed (small (d := d) (p := p) μ) (work q p d) :=
    Computed.fixed ((unif (Vec q d)).prod (noise μ p)) F (fun w => image_cost _ _)
  have hi : Computed (fun _ : Rows q p d => unif (Vec q p)) (work q p d) :=
    Computed.fixed (unif (Vec q p)) (fun w _ => w) (fun _ => (IsProj.const _).hasCirc)
  have he : Indist H ε (joint (unif (Rows q p d)) (small μ))
      (joint (unif (Rows q p d)) (fun _ => unif (Vec q p))) := h
  have t := many J _ hc hi he room
  rwa [copies,copies,Law.bind_const,← unif_fun] at t

theorem split_many (J : Type) [Fintype J] (h : (lwe q d (p+1) μ).DecisionHard H ε)
    (room : S + Fintype.card J * work q (p+1) d ≤ H) :
    Indist S (Fintype.card J*ε) (copies J (unif (Aug q p d)) (large μ)) (unif _) := by
  let P := fun (x : J → Vec q (p+1)) j => cut (x j)
  have hp : IsProj P := by unfold P cut; fun_prop
  have hu : law P = unif _ := by
    rw [law_pi_eq_pi (fun _ : J => cut (X := ZMod q) (p := p)),unif_pi]
    simp only [cut_uniform]
  have hv := (many_lwe μ J h room).map_proj hp
  rw [show (unif _).map P = _ from hu,copies,Law.bind_map] at hv
  unfold copies
  rw [← cut_uniform (p := p) (Vec q d),law,Law.map_bind]
  have eq (a : Rows q (p+1) d) : ((small μ a).iid J).map P = (large μ (cut a)).iid J := by
    rw [← cut_small]
    exact (Law.pi_map (fun _ : J => small μ a) (fun _ => cut)).symm
  simp only [eq] at hv
  exact hv

theorem tail_many (J : Type) [Fintype J] (h : (lwe q d (p+1) μ).DecisionHard H ε)
    (room : S + Fintype.card J * work q (p+1) d ≤ H) :
    Indist S (Fintype.card J*ε) (copies J (unif (Rows q p d)) (small μ)) (unif _) := by
  let P := fun (w : J → Row q p) j => (w j).1
  have hp : IsProj P := by unfold P; fun_prop
  have hu : law P = unif _ := by
    rw [law_pi_eq_pi (fun _ : J => (Prod.fst : Row q p → Vec q p)),unif_pi]
    simp only [law,unif_prod,Law.bind_map,Law.map_map,Law.map_const,Law.bind_pure]
  have hv := (split_many μ J h room).map_proj hp
  have eq (a : Aug q p d) : ((large μ a).iid J).map P = (small μ a.1).iid J := by
    have fst : (large μ a).map Prod.fst = small μ a.1 := by
      simp only [large,full,small,plain,Law.bind_map,Law.map_map,Law.map_const,Law.bind_pure_comp]
    rw [← fst]
    exact (Law.pi_map (fun _ : J => large μ a) (fun _ => Prod.fst)).symm
  rw [show (unif _).map P = _ from hu,copies,unif_prod,Law.bind_bind] at hv
  simp only [Law.map_bind,Law.bind_map,eq,Law.bind_const] at hv
  exact hv
end CompactFE.Binary
