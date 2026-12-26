module
public import FE.DecodeClock
public import FE.Residue
public import FE.NumberTime
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Canonical listing of the residue alphabet. The decoder takes
ordinary binary integer data as input, including its weight table. -/
noncomputable section
namespace CompactFE.Machine
open Complexity Interval Cryptography
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2300000
variable {α : Type} {e : α → Complexity.Tree} {d : α → ℕ}

theorem residue_range (m : ℕ) :
    clip m = ((Finset.range (2*m^2)).image
      (fun i => ((i:ℤ)-(m:ℤ)^2 : ℤ) : ℕ → ℤ)).image
        (fun z : ℤ => (z : ZMod (modulus m))) := by
  unfold clip
  congr 1
  ext i
  simp only [Finset.mem_Icc,Finset.mem_image,Finset.mem_range]
  constructor
  · intro h
    refine ⟨(i+(m:ℤ)^2).toNat,?_,by omega⟩
    rw [← Int.ofNat_lt]
    push_cast; omega
  · rintro ⟨x,hx,rfl⟩
    rw [← Int.ofNat_lt] at hx
    push_cast at hx; omega

theorem clip_time (hd : PTime e d) :
    PTime e fun i => sorted (clip (d i)) := by
  have H := modulus_time hd
  simp only [residue_range]
  apply PTime.sorted
  polytime

def draw (m : ℕ) (w : ZMod (modulus m) → Word) (x : Str (coins m)) :=
  sample (sorted (clip m)) (den m) (fun r => (w r).val) (samples m) (coins m) x

theorem draw_time (hd : PTime e d) {x : ∀ i, Str (coins (d i))}
    (hx : PTime e x) {w : ∀ i, ZMod (modulus (d i)) → Word} (hw : PTime e w)
    (le : ∀ i r, (w i r).val ≤ den (d i)) :
    PTime e fun i => draw (d i) (w i) (x i) := by
  have hq := modulus_time hd
  have hx₀ : PTime e fun i => (default : ZMod (modulus (d i))) := by
    have eq : ∀ q : ℕ, (default : ZMod q) = 0 := by intro q; cases q <;> rfl
    simp only [eq]
    exact (BTime.zeroZMod (e := e)).ptimeZMod hq.pbound
  have C := seed_coins hd
  have L := (BTime.const 2).powNat C
  have M : BTime e fun i => den (d i) := (L.mulNat (.const 2)).mulNat (show PTime e (fun i => 2*(d i)^2) by ptime).btime
  have pos := PTime.pair L (number_time C hx)
  exact decode_time (w := fun i r => (w i r).val) (Listed.zmod hq).bounded hx₀ (clip_time hd)
    M hw le pos (count hd)

theorem canonical_good {m : ℕ} (hm : 0 < m) :
    Close (samplingLoss m) (law (draw m (fun r => ⟨ticks hm r⟩)))
      ((errors m hm).iid (Fin (samples m))) := by
  exact residue_good hm
end CompactFE.Machine
