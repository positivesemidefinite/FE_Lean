module
public import FE.PunctureCost
public import FE.ItemBuild
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The circuits obfuscated one at a time in the large topology.
Their gate counts involve the address length, with no factor for the
total number of garbled rows or of random bits. -/
noncomputable section
namespace CompactFE.Topology
open Dynamic Complexity Cryptography AnyInput
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {n p k c g : ℕ} {I : Type}

theorem threshold (d : ℕ) :
    HasCirc (fun x : Str p => if ((binEquiv p).symm x).val < d then (1:F2) else 0) (6*p) := by
  by_cases h : d < 2^p
  · have H := (Interval.lt_cost p).comp_proj (IsProj.id.prodMk (IsProj.const (bin p d)))
    exact H.congr fun x => by rw [num_bin h]; rfl
  · refine (IsProj.const (1:F2)).hasCirc.congr fun x => ?_
    exact if_pos (((binEquiv p).symm x).isLt.trans_le (le_of_not_gt h))

def roots (p k g : ℕ) := walk p k g + p*searchPrice p k g
def bodyPrice (p k g c : ℕ) :=
  let v := GC.price k c
  v + (2*v+1)*(6*p+3+roots p k g)
def itemPrice (p k g c : ℕ) := p + bodyPrice p k g c + 3

theorem item_circuit (G : Str k → Str k × Str k) (j : Fin k)
    (f : Query n) (pad : PadFor f k) (input : I → Str p → Str n)
    (hg : HasCirc G g) (hp : LocalCirc pad c) (hi : ∀ i, IsProj (input i))
    (a : Idx (Message f k)) (z) :
    HasCirc ((circuit G (binEquiv p).symm j f pad input).item a z) (itemPrice p k g c) := by
  let V := Idx (TapeFor f k)
  rcases z with ⟨i,i',d,r|⟨t,w,y⟩⟩
  all_goals
    let fill (x : Str p) := if ((binEquiv p).symm x).val < d then input i' x else input i x
    have H : LocalCirc fill (6*p+3) := by
      intro q
      have l := (hi i').bit q
      have r₀ := (hi i).bit q
      refine (((threshold (p := p) d).ite (l.hasCirc (s := 0)) (r₀.hasCirc (s := 0))).mono
        (by simp)).congr fun x => ?_
      unfold fill; split <;> simp_all only [ite_false,if_pos,zero_ne_one]
    have work (Y : Str p → Root V k) (cost : LocalCirc Y (roots p k g)) :
        HasCirc (fun x => emit f pad j (fill x,Y x) a) (bodyPrice p k g c) := by
      have E := (emit_cost f pad j hp) ⟨a,()⟩
      exact E.comp_local ((H.mono (Nat.le_add_right _ (roots p k g))).prodMk
        (cost.mono (Nat.le_add_left _ _)))
  · have U : LocalCirc (fun x : Str p => fun v : V => leaf G id (r v) x) (roots p k g) :=
      LocalCirc.pi fun v => ((leaf_cost hg (r v)).mono (Nat.le_add_right _ _)).localCirc
    refine ((work _ U).mono (by unfold itemPrice; omega)).congr fun x => ?_
    simp only [Layout.item,Layout.filling,circuit,emit,fill]
    split <;> rfl
  · have U : LocalCirc (fun x : Str p => fun v : V => off G id (w v) x) (roots p k g) :=
      LocalCirc.pi fun v => ((off_cost hg (w v)).mono (Nat.le_add_left _ _)).localCirc
    have T := (hasCirc_eq_const t).ite ((IsProj.const (y a)).hasCirc (s := 0)) (work _ U)
    refine (T.mono (by simp [itemPrice])).congr fun x => ?_
    simp only [Layout.item,Layout.filling,circuit,emit,fill]
    by_cases h : x = t
    · simp [h]
    · simp only [if_neg (Ne.symm h),if_neg h,if_neg (zero_ne_one : (0:F2) ≠ 1)]
      split <;> rfl

end CompactFE.Topology
