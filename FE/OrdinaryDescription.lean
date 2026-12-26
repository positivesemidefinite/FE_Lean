module
public import FE.SharedPrint
public import FE.BatchTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Only the jobs issued on the ordinary branch of the item hybrid
require a uniform description algorithm. This remains true for both
fillings of the outer public topology. -/
noncomputable section
namespace CompactFE.Dynamic
open Small Topology Complexity Cryptography ThreeXors.Paper
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2600000
variable {κ c₀ p k : ℕ} {I V J : Type} [Fintype V] [Fintype J]
variable {run : ItemState I V J p k → Str p → F2}

theorem extend_description (P : ObfuscatorParameters κ c₀) (hl : 0 < P.l)
    (hx : len (Str p) ≤ P.l) (hy : len F2 ≤ P.t) (hc : ∀ i, HasCirc (run i) P.t)
    (hj : ∀ i i' d t, HasCirc
      (fun v : Data V J F2 p k × Str p => run (i,i',d,.inr (t,v.1)) v.2) P.t)
    (alg : I → Root V k → Description P.l P.t P.t)
    (good : ∀ i r, (alg i r).run = fun v => (ordered hy).write
      (run (i,i,0,.inl r) ((ordered hx).read v))) :
    ∃ C : Compiler P.l P.t run, Wired (Job.mk P C) ∧ Joint (Job.mk P C) ∧
      C.input = (ordered hx).write ∧ C.output = (ordered hy).read ∧
      ∀ i r, C.code (i,i,0,.inl r) = alg i r := by
  let a := ordered hx
  let b := ordered hy
  have wide (i i' d t) := shared_description (X := Data V J F2 p k)
    (f := fun x v => b.write (run (i,i',d,.inr (t,x)) (a.read v))) hl
    (b.writeWire.comp_circ ((hj i i' d t).comp_proj
      (IsProj.id.fst.prodMk (a.readWire.comp IsProj.id.snd))))
  choose c cost works using wide
  choose e ok using fun z => describe_exists hl (b.writeWire.comp_circ ((hc z).comp_proj a.readWire))
  let codes : ItemState I V J p k → Description P.l P.t P.t
    | (i,j,d,.inl r) => if i = j ∧ d = 0 then alg i r else e (i,j,d,.inl r)
    | (i,j,d,.inr (t,x)) => c i j d t x
  have spec (z) : (codes z).run = fun v => b.write (run z (a.read v)) := by
    rcases z with ⟨i,j,d,r|⟨t,x⟩⟩
    · simp only [codes]
      split
      · next h => obtain ⟨rfl,rfl⟩ := h; exact good _ _
      · exact ok _
    · exact works _ _ _ _ _
  refine ⟨⟨codes,a.write,b.read,?_,?_⟩,⟨a.writeWire,b.readWire⟩,cost,rfl,rfl,?_⟩
  · intro z x
    rw [spec]; dsimp -failIfUnchanged only; rw [a.left,b.left]
  · intro i j h
    rw [spec,spec,h]
  · intro i r
    simp [codes]

end CompactFE.Dynamic
