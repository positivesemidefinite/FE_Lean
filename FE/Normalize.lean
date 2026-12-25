module
public import FE.GCPrivacy
@[expose] public section


/-! Translate the fan-in-two netlist accepted by the FE interface to the
programmable circuit used by the point-and-permute proof. -/
noncomputable section
namespace CompactFE.GC
open Cryptography Complexity
open scoped Classical
variable {n o s k : ℕ}

def toGates (C : Gates (Fin n) (Fin o) s) : Pke.Gates (Fin n) (Fin o) s :=
  ⟨C.op,C.left,C.right,C.out⟩

theorem gates_run (C : Gates (Fin n) (Fin o) s) (x : Str n) :
    (toGates C).run x = C.run x := by
  have he : C.value x = (toGates C).value x := by
    symm
    apply Pke.Gates.value_unique
    intro g
    rw [Gates.value]
    rfl
  unfold Gates.run Pke.Gates.run
  rw [he]
  rfl

theorem size (C : Gates (Fin n) (Fin o) s) : Pke.HasCirc C.run s := by
  apply Pke.hasCirc_iff_gates.mpr
  let a : Pke.Idx (Str o) → Fin o := fun x => x.1
  let b : Fin n → Pke.Idx (Str n) := fun i => ⟨i,()⟩
  refine ⟨(toGates C).rename b a,fun x => ?_⟩
  rw [Pke.Gates.run_rename]
  exact congrArg (fun y : Str o => Pke.bits y) (gates_run C x)

abbrev Nodes (n o s : ℕ) := Fin n ⊕ Fin (s+n) ⊕ Fin o

theorem normalize (C : Gates (Fin n) (Fin o) s) (hn : 2 ≤ n) :
    ∃ N : Pke.Net (Fin n) (Fin n) (Nodes n o s) (Fin o),
      N.Computes (fun x y => C.run (y+x)) := by
  let v : Str n × Str n → Str n := fun z => z.2 + z.1
  have hv : Pke.HasCirc v n := by
    have hh := (Pke.IsProj.id (α := Str n × Str n)).snd.hasCirc (s := 0)
    have hh' := (Pke.IsProj.id (α := Str n × Str n)).fst.hasCirc (s := 0)
    simpa only [Str,Pke.len_fun,Pke.len_F2,Fintype.card_fin,mul_one,zero_add] using hh.add hh'
  obtain ⟨G,hG⟩ := Pke.hasCirc_iff_gates.mp ((size C).comp hv)
  let a : Pke.Idx (Str n × Str n) → Fin n ⊕ Fin n :=
    Sum.elim (fun i => Sum.inl i.1) (fun i => Sum.inr i.1)
  let b : Fin o → Pke.Idx (Str o) := fun i => ⟨i,()⟩
  have e : (fun x y => (G.rename a b).run (Sum.elim x y)) =
      (fun x y : Str n => C.run (y+x)) := by
    funext x y
    rw [Pke.Gates.run_rename]
    have w : (fun i => Sum.elim x y (a i)) = Pke.bits (x,y) := by
      funext i
      cases i <;> rfl
    rw [w,hG]
    rfl
  let i₀ : Fin n := ⟨0,by omega⟩
  let i₁ : Fin n := ⟨1,by omega⟩
  refine ⟨(G.rename a b).net i₀ i₁,?_⟩
  rw [← e]
  exact (G.rename a b).computes_net _ _ (by simp [i₀,i₁])

end CompactFE.GC
