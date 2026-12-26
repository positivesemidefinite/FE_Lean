module
public import FE.Specialize
public import FE.ObfCost
public import FE.ItemTests
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Compile an item using the same gate list for all fillings of a
punctured input. Its ordinary and punctured versions have identical
padding on every input. -/
noncomputable section
namespace CompactFE.Small
open Cryptography Complexity ThreeXors.Paper
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {X : Type} [Bits X] {l t : ℕ}

theorem shared_description (hl : 0 < l) {f : X → Str l → Str t}
    (h : HasCirc (Function.uncurry f) t) :
    ∃ c : X → Description l t t, HasCirc c (4*(l+t+t)^2) ∧ ∀ x, (c x).run = f x := by
  obtain ⟨C,hC⟩ := hasCirc_iff_gates.mp h
  let G : Template X l t := C.rename (Sum.map id (fun i => i.1)) (fun k => ⟨k,()⟩)
  refine ⟨fun x => describe (specialize G x),specialization_cost G,fun x => ?_⟩
  rw [run_describe hl]
  funext v i
  rw [run_specialize,Gates.run_rename]
  have e : (fun j : Idx (X × Str l) => Sum.elim (bits x) v (Sum.map id (fun i => i.1) j)) =
      bits (x,v) := by
    funext j
    rcases j with i | i <;> rfl
  rw [e]
  exact congrFun (hC (x,v)) ⟨i,()⟩

end CompactFE.Small
namespace CompactFE.Dynamic
open Small Topology Complexity Cryptography ThreeXors.Paper
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {κ c₀ a₀ z p k g : ℕ} {I V J : Type} [Fintype V] [Fintype J]

abbrev ItemState (I V J : Type) (p k : ℕ) := Topology.State I V J F2 p k
variable {run : ItemState I V J p k → Str p → F2}

def Wired {Y Z : Type} [Bits Y] [Bits Z] {A : Type} {f : A → Y → Z} (B : Job κ c₀ f) :=
  IsProj B.compile.input ∧ IsProj B.compile.output

def Joint (B : Job κ c₀ run) :=
  ∀ i i' d t, HasCirc (fun x : Data V J F2 p k => B.compile.code (i,i',d,.inr (t,x)))
    (4*(B.p.l+B.p.t+B.p.t)^2)

theorem job_of_joint (P : ObfuscatorParameters κ c₀) (hl : 0 < P.l)
    (hx : len (Str p) ≤ P.l) (hy : len F2 ≤ P.t) (hc : ∀ i, HasCirc (run i) P.t)
    (hj : ∀ i i' d t, HasCirc
      (fun v : Data V J F2 p k × Str p => run (i,i',d,.inr (t,v.1)) v.2) P.t) :
    ∃ B : Job κ c₀ run, B.p = P ∧ Wired B ∧ Joint B := by
  let a := ordered hx
  let b := ordered hy
  have wide (i i' d t) := shared_description (X := Data V J F2 p k)
    (f := fun x v => b.write (run (i,i',d,.inr (t,x)) (a.read v))) hl
    (b.writeWire.comp_circ ((hj i i' d t).comp_proj
      (IsProj.id.fst.prodMk (a.readWire.comp IsProj.id.snd))))
  choose c cost works using wide
  choose e ok using fun z => describe_exists hl (b.writeWire.comp_circ ((hc z).comp_proj a.readWire))
  let codes : ItemState I V J p k → Description P.l P.t P.t
    | (i,j,d,.inl r) => e (i,j,d,.inl r)
    | (i,j,d,.inr (t,x)) => c i j d t x
  have spec (z) : (codes z).run = fun v => b.write (run z (a.read v)) := by
    rcases z with ⟨i,j,d,r|⟨t,x⟩⟩
    · exact ok _
    · exact works _ _ _ _ _
  refine ⟨⟨P,codes,a.write,b.read,?_,?_⟩,rfl,⟨a.writeWire,b.readWire⟩,cost⟩
  · intro z x
    rw [spec]; dsimp -failIfUnchanged only; rw [a.left,b.left]
  · intro i j h
    rw [spec,spec,h]

theorem print_joint (B : Job κ c₀ run) (O : Obf κ c₀ a₀)
    (small : HasCirc (Function.uncurry fun w => (O B.p w).obf) g) (joint : Joint B)
    (i i' : I) (d : ℕ) (t : Str p) (r : Package B.p a₀) :
    HasCirc (fun x : Data V J F2 p k => B.fixed O (i,i',d,.inr (t,x)) r)
      (g + 4*(B.p.l+B.p.t+B.p.t)^2) := by
  have C := joint i i' d t
  have H := small.comp (((IsProj.const r.1).hasCirc (s := 0)).prodMk
    (C.prodMk ((IsProj.const r.2).hasCirc (s := 0))))
  exact (ordered (X := Package B.p a₀) le_rfl).writeWire.comp_circ
    ((((IsProj.const r.1).hasCirc (s := 0)).prodMk H).mono (by omega))

end CompactFE.Dynamic
