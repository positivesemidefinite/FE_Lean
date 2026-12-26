module
public import FE.Descriptions
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A common padding of an entire family of circuits. On all inputs,
including noncanonical encodings, the circuit reads only its data wires. -/
noncomputable section
namespace CompactFE.Small
open Cryptography Complexity ThreeXors.Paper
open scoped Classical
variable {I X Y : Type} {l t : ℕ}

structure Padding (X : Type) [Bits X] (l : ℕ) where
  write : X → Str l
  read : Str l → X
  writeWire : IsProj write
  readWire : IsProj read
  left : Function.LeftInverse read write

variable [Bits X] [AddCommGroup X] [LinearBits X]
variable [Bits Y] [AddCommGroup Y] [LinearBits Y]

def padding (h : len X ≤ l) : Padding X l := by
  let e : Idx X ↪ Fin l := Classical.choice (Function.Embedding.nonempty_of_card_le
    (by simpa only [card_idx,Fintype.card_fin] using h : Fintype.card (Idx X) ≤ Fintype.card (Fin l)))
  let w := fun (x : X) (j : Fin l) =>
    if h : ∃ i, e i = j then bit h.choose x else 0
  let r := fun z : Str l => (bitsEquiv X).symm (fun i => z (e i))
  refine ⟨w,r,?_,?_,?_⟩
  · rintro ⟨j,_⟩
    change (fun x => w x j) ∈ _
    by_cases hj : ∃ i, e i = j
    · simp only [w,dif_pos hj]
      exact bit_mem_inputs _
    · simp only [w,dif_neg hj]
      exact const_mem_inputs _
  · intro j
    simp only [r,bit_bitsEquiv_symm]
    exact Or.inl ⟨⟨e j,()⟩,rfl⟩
  · intro x
    apply (bitsEquiv X).injective
    simp only [r,AddEquiv.apply_symm_apply]
    funext j
    have hj : ∃ i, e i = e j := ⟨j,rfl⟩
    simp only [w,dif_pos hj,e.injective hj.choose_spec]
    rfl

theorem describe_exists (hl : 0 < l) {f : Str l → Str t} (h : HasCirc f t) :
    ∃ c : Description l t t, c.run = f := by
  obtain ⟨C,hC⟩ := hasCirc_iff_gates.mp h
  let G := C.rename (fun i => i.1) (fun j : Fin t => ⟨j,()⟩)
  refine ⟨describe G,?_⟩
  rw [run_describe hl]
  funext x j
  unfold G
  rw [Gates.run_rename]
  exact congrFun (hC x) ⟨j,()⟩

def compile {run : I → X → Y} (hl : 0 < l) (hx : len X ≤ l) (hy : len Y ≤ t)
    (cost : ∀ i, HasCirc (run i) t) : Compiler l t run := by
  let a := padding hx
  let b := padding hy
  have data (i : I) := describe_exists hl (b.writeWire.comp_circ ((cost i).comp_proj a.readWire))
  choose code hc using data
  refine ⟨code,a.write,b.read,?_,?_⟩
  · intro i x
    rw [hc]
    change b.read (b.write (run i (a.read (a.write x)))) = _
    rw [a.left x,b.left]
  · intro i j e
    rw [hc,hc,e]
end CompactFE.Small
