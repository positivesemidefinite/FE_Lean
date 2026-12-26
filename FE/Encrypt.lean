module
public import FE.Reserve
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A circuit bound for actual encryption. The flag is computed once
and the stream is expanded once, including at the selective scale. -/
noncomputable section
namespace CompactFE.Dynamic
open Complexity Cryptography Stretch Target
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 2600000
variable {n a b k l d t c g e : ℕ} {M : Type} [Bits M]

theorem Draw.step_cost (D : Draw d)
    (h : HasCirc (fun w : State d => raw D.sampler w.1 w.2) c) : HasCirc D.step c := by
  obtain ⟨hw,_⟩ := halves_spec (shortSeed d)
  apply IsProj.comp_circ (g := rearrange (M := PublicMatrix d) (halves (shortSeed d)))
    _ (((IsProj.id.fst.hasCirc (s := 0)).prodMk ((wire_bits D.fits).comp_circ h)).mono
      (by omega : 0+c ≤ c))
  exact (hw.comp IsProj.id.snd).fst.prodMk (IsProj.id.fst.prodMk (hw.comp IsProj.id.snd).snd)

theorem Draw.expand_cost (D : Draw d) (Y : Type) [Bits Y] [AddCommGroup Y] [LinearBits Y] [Finite Y] [Coded (Idx Y)]
    (h : HasCirc (fun w : State d => raw D.sampler w.1 w.2) c) :
    HasCirc (D.produce Y) (len Y*c) :=
  (select_proj Y D.bits).comp_circ
    ((cost (D.step_cost h) (len Y)).comp_proj (start_proj d))

def route (z : F2 × Bundle n k × Str n) :=
  chooseRows (if z.1 = 1 then outer z.2.1 else 0) z.2.2

theorem route_cost : HasCirc (route (n := n) (k := k)) (n*(2+3*k+3*(1+k))) := by
  let X := F2 × Bundle n k × Str n
  refine (HasCirc.pi_const (s := 2+3*k+3*(1+k)) (δ := fun _ : Fin n => Lbl k) (f := route) ?_).mono (by rw [Fintype.card_fin])
  intro i
  let val (x : X) := x.2.2 i + x.2.1.1 i
  have v : HasCirc val 1 := IsProj.op (· + ·) (by fun_prop) (by fun_prop)
  have pick (j : F2) : HasCirc (fun x : X => x.2.1.2 i j) 0 :=
    IsProj.hasCirc (by fun_prop)
  have full : HasCirc (fun x : X => (val x,x.2.1.2 i (val x))) (2+3*k) := by
    refine ((v.prodMk (v.ite (pick 1) (pick 0))).congr ?_).mono ?_
    · intro x
      rcases F2.eq_zero_or_one (val x) with h|h <;> simp [h]
    · simp [Str]; omega
  have flag : HasCirc (fun x : X => x.1) 0 := IsProj.id.fst.hasCirc
  refine ((flag.ite full ((IsProj.const (0 : Lbl k)).hasCirc (s := 0))).congr ?_).mono ?_
  · intro x
    unfold route chooseRows
    split <;> rfl
  · simp [Str]

def encCost (n k g c e : ℕ) := g + (n*(2+3*k+3*(1+k)) + ((n+n*(2*k))*c+e))

namespace Construction
variable {κ c₀ a₀ : ℕ} {u : ℚ} {sel : Bool} (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)

abbrev Evaluation (i : Index) :=
  Function.uncurry (((D.sender i).print O).eval)

theorem encrypt_cost (i : Index)
    (pub : HasCirc (fun w : State (shortDim u i) => raw (D.short i).sampler w.1 w.2) g)
    (priv : HasCirc (fun w : State (longDim u sel i) => raw (D.long i).sampler w.1 w.2) c)
    (ev : HasCirc (D.Evaluation O i) e) :
    HasCirc ((D.family O).encrypt i) (encCost i.2 (Target.k u sel i) g c e) := by
  let X := Pub u (D.family O).width i × Str i.2 × Str (a u i)
  have tag : HasCirc (fun x : X => (D.short i).tag x.1.1 x.2.2) g :=
    ((wire_bits (D.short i).fits).comp_circ pub).comp_proj (f := fun x : X => (x.1.1,x.2.2)) (by fun_prop)
  let Y := Lbl (Target.k u sel i) × Str i.2
  have seed : HasCirc (fun x : X => (D.Evaluation O i (x.1.2,x.2.2),x.2.1)) e :=
    (ev.comp_proj (f := fun x : X => (x.1.2,x.2.2)) (by fun_prop)).prodMk
      (IsProj.id.snd.fst.hasCirc (s := 0))
  have exp := (D.long i).expand_cost (Bundle i.2 (Target.k u sel i)) priv
  have exp' : HasCirc (fun y : Y => (D.core i).R y.1.2) ((i.2+i.2*(2*Target.k u sel i))*c) := by
    have two : Fintype.card F2 = 2 := ZMod.card _
    simp only [Bundle,Str,len_prod,len_fun,Fintype.card_fin,len_F2,mul_one,two] at exp
    exact exp.comp_proj IsProj.id.fst.snd
  have feed : HasCirc (fun y : Y => (y.1.1,(D.core i).R y.1.2,y.2)) ((i.2+i.2*(2*Target.k u sel i))*c) :=
    ((IsProj.id.fst.fst.hasCirc (s := 0)).prodMk
      (exp'.prodMk (IsProj.id.snd.hasCirc (s := 0)))).mono (by omega)
  exact tag.prodMk (route_cost.comp (feed.comp seed))
end Construction
end CompactFE.Dynamic
