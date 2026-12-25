module
public import FE.Row
@[expose] public section


/-! Independent rows with common auxiliary input. Every side row uses
its own coins but the original challenge matrix. The gate budget is
charged for these rows, including those after the challenge index. -/
noncomputable section
namespace CompactFE.Binary
open Cryptography Complexity
open scoped Classical
set_option maxHeartbeats 2600000
variable {X Y Z Ω : Type} [Bits X] [Bits Y] [Bits Z] {S H c t : ℕ} {ε : ℝ}

structure Computed (f : X → Law Y) (c : ℕ) : Prop where
  repr : ∃ D : Law {g : X → Y // HasCirc g c}, ∀ x, f x = D.map fun g => g.val x

namespace Computed
variable {f : X → Law Y} {g : Y → Law Z}
theorem fixed (μ : Law Ω) (h : Ω → X → Y) (cost : ∀ w, HasCirc (h w) c) :
    Computed (fun x => μ.map fun w => h w x) c :=
  ⟨μ.map (fun w => ⟨h w,cost w⟩), fun _ => rfl⟩

theorem post (hf : Computed f c) {μ ν : Law X} (h : Indist H ε μ ν) (le : S+c ≤ H) :
    Indist S ε (μ.bind f) (ν.bind f) := by
  obtain ⟨D,r⟩ := hf.repr
  rw [funext r]
  unfold Law.map
  rw [Law.bind_comm μ D,Law.bind_comm ν D]
  exact Indist.bind D fun z => h.map z.property le

theorem parallel (hf : Computed f c) (J : Type) [Fintype J] :
    Computed (fun x : J → X => Law.pi fun j => f (x j)) (Fintype.card J*c) := by
  obtain ⟨D,r⟩ := hf.repr
  let h := fun (w : J → {g : X → Y // HasCirc g c}) (x : J → X) j => (w j).val (x j)
  have hc : ∀ w, HasCirc (h w) (Fintype.card J*c) :=
    fun w => HasCirc.pi_const fun j => (w j).property.comp_proj (IsProj.apply j)
  have eq (x : J → X) : (Law.pi fun j => f (x j)) = (D.iid J).map (fun w => h w x) := by
    simp only [r]
    exact Law.pi_map (fun _ : J => D) fun j z => z.val (x j)
  rw [funext eq]
  exact fixed _ h hc
end Computed

def joint (μ : Law X) (f : X → Law Y) := μ.bind fun x => (f x).map fun y => (x,y)
def copies (J : Type) [Fintype J] (μ : Law X) (f : X → Law Y) :=
  μ.bind fun x => (f x).iid J

theorem many (J : Type) [Fintype J] (μ : Law X) {f g : X → Law Y}
    (hf : Computed f c) (hg : Computed g c)
    (hard : Indist H ε (joint μ f) (joint μ g)) (le : S + Fintype.card J*c ≤ H) :
    Indist S (Fintype.card J*ε) (copies J μ f) (copies J μ g) := by
  let L := fun (U : Finset J) => μ.bind fun x => Law.pi fun i => if i ∈ U then f x else g x
  have cmp := Indist.chain_insert (s := S) (e := fun _ : J => ε)
    (fun _ => 0) (H := L) (fun a U ha _ => ?_) Finset.univ
  · simpa [L,copies,Law.iid] using cmp
  let F := fun j : J => if j ∈ U then f else g
  have yes (j) : Computed (F j) c := by unfold F; split <;> assumption
  choose D r using fun j => (yes j).repr
  let swap := fun (w : J → {g : X → Y // HasCirc g c}) (z : X × Y) =>
    Function.update (fun j => (w j).val z.1) a z.2
  have cost (w) : HasCirc (swap w) (Fintype.card J*c) := by
    apply HasCirc.pi_const
    intro j
    by_cases hj : j = a
    · simp only [swap,hj,Function.update_self]
      exact IsProj.id.snd.hasCirc
    · simp only [swap,Function.update_of_ne hj]
      exact (w j).property.comp_proj IsProj.id.fst
  let K := fun (z : X × Y) => (Law.pi D).map fun w => swap w z
  have applyK (u : X → Law Y) :
      (joint μ u).bind K = μ.bind fun x =>
        Law.pi (Function.update (fun i => F i x) a (u x)) := by
    simp only [joint,Law.bind_bind,Law.map_bind]
    apply Law.bind_congr
    intro x
    rw [Law.pi_update]
    conv_rhs => unfold Law.map; rw [Law.bind_comm]
    have eq : Law.pi (fun i => F i x) = (Law.pi D).map (fun w i => (w i).val x) := by
      simp only [r]
      exact Law.pi_map D (fun _ z => z.val x)
    rw [eq]
    rfl
  have one := (Computed.fixed (Law.pi D) swap cost).post hard le
  change Indist S ε ((joint μ f).bind K) ((joint μ g).bind K) at one
  rw [applyK,applyK] at one
  have left (x : X) : Function.update (fun i => F i x) a (f x) =
      fun i => if i ∈ insert a U then f x else g x := by
    funext j
    by_cases e : j = a
    · subst j; simp
    · simp [e,F,ite_apply]
  have right (x : X) : Function.update (fun i => F i x) a (g x) =
      fun i => if i ∈ U then f x else g x := by
    funext j
    by_cases e : j = a
    · subst j; simp [ha]
    · simp [e,F,ite_apply]
  simp only [left,right] at one
  exact one
end CompactFE.Binary
