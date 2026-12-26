module
public import FE.SharedPrint
public import FE.ItemCompiler
public import FE.Sibling
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The punctures and the replacement literal are now live input wires.
Only the addressed bits are used in each item. -/
noncomputable section
namespace CompactFE.Topology
open Dynamic Target Complexity Cryptography AnyInput Arrays Filter Shared ThreeXors.Paper
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 4200000
variable {κ c₀ a₀ z p a n k d u g c : ℕ} {I Y : Type} {run : I → Str p → Y}

abbrev Live (f : Query n) (p k : ℕ) :=
  Data (Idx (TapeFor f k)) (Idx (Message f k)) F2 p k

theorem joint_item (G : Str k → Str k × Str k) (j : Fin k)
    (f : Query n) (pad : PadFor f k) (input : I → Str p → Str n)
    (hg : HasCirc G g) (hp : LocalCirc pad c) (hi : ∀ i, IsProj (input i))
    (hk : p+2 ≤ 3*k) (a : Idx (Message f k)) (i i' : I) (d : ℕ) (t : Str p) :
    HasCirc (fun v : Live f p k × Str p =>
      (circuit G (binEquiv p).symm j f pad input).item a (i,i',d,.inr (t,v.1)) v.2)
      (itemPrice p k g c) := by
  let V := Idx (TapeFor f k)
  let Z := Live f p k × Str p
  let fill (x : Str p) := if ((binEquiv p).symm x).val < d then input i' x else input i x
  have H : LocalCirc fill (6*p+3) := by
    intro q
    have l := (hi i').bit q
    have r := (hi i).bit q
    refine (((threshold (p := p) d).ite (l.hasCirc (s := 0)) (r.hasCirc (s := 0))).mono
      (by simp)).congr fun x => ?_
    unfold fill; split <;> simp_all only [ite_false,if_pos,zero_ne_one]
  let R (z : Z) := fun v : V => off G id (z.1.1 v) z.2
  have W : siblingsWork p k g ≤ roots p k g := by
    unfold siblingsWork roots searchPrice
    rw [add_comm (walk p k g) _]
    unfold walk
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have U : LocalCirc R (roots p k g) := by
    refine LocalCirc.pi fun v => ?_
    exact ((siblings_cost hg).comp_proj (show IsProj (fun x : Z => (x.1.1 v,x.2)) by
      unfold Z Live Data Punctures Siblings; fun_prop)).localCirc.mono W
  have L : HasCirc (fun x : Z => emit f pad j (fill x.2,R x) a) (bodyPrice p k g c) :=
    ((emit_cost f pad j hp) ⟨a,()⟩).comp_local
      (((H.comp_proj IsProj.id.snd).mono (Nat.le_add_right _ (roots p k g))).prodMk
        (U.mono (Nat.le_add_left _ _)))
  have P : IsProj (fun x : Z => x.1.2 a) := by unfold Z Live Data; fun_prop
  have T := ((hasCirc_eq_const t).comp_proj (show IsProj (fun x : Z => x.2) from IsProj.id.snd)).ite
    (P.hasCirc (s := 0)) L
  refine (T.mono (by simp [itemPrice])).congr fun x => ?_
  simp only [Layout.item,Layout.filling,circuit,emit,fill,R]
  by_cases h : x.2 = t
  · simp [h]
  · simp only [if_neg (Ne.symm h),if_neg h,if_neg (zero_ne_one : (0:F2) ≠ 1)]
    split <;> rfl

theorem joint_program (F : Program run) (ha : 44 ≤ a) (hp : p ≤ 2*a)
    (hn : F.n + querySize F.f ≤ 2^a)
    (hk : Le (longSeed (dim u (2*a))) (a/4)) (hd : 0 < dim u (2*a))
    (hu : 0 < u) (D : Draw (dim u (2*a))) (hs : D.sampler = Interval.sampler hd)
    (j : Fin (longSeed (dim u (2*a)))) (v) (i i' : I) (e : ℕ) (t : Str p) :
    HasCirc (fun w : Live F.f p (longSeed (dim u (2*a))) × Str p =>
      (programmed F D j).item v (i,i',e,.inr (t,w.1)) w.2) (priceAt u (2*a)) := by
  have H : HasCirc (fun w : Stretch.State (dim u (2*a)) => raw D.sampler w.1 w.2)
      (Interval.rawGates (dim u (2*a))) := by
    rw [hs]; exact Interval.raw_cost hd ⟨_,rfl⟩
  have C := D.expand_cost (Str (longSeed (dim u (2*a))) × Str (longSeed (dim u (2*a)))) H
  have B := D.indexed_cost (Pke.Garble.Pads (longSeed (dim u (2*a))) (GC.Nodes (F.n+2) F.f.1 F.f.2.1)) j C
  have dep := depth_le F.f ha hn hk
  have high : 2*a ≤ dim u (2*a) :=
    (Nat.le_self_pow hu.ne' _).trans (dim_bounds _ (by omega)).1
  have width : p+2 ≤ 3*longSeed (dim u (2*a)) := by unfold longSeed shortSeed coins; omega
  apply (joint_item _ j F.f _ F.input C B F.wiring width v i i' e t).mono
  apply le_trans _ (Nat.le_add_right _ _ : _ ≤ priceAt u (2*a))
  unfold itemPrice bodyPrice GC.price roots walk searchPrice
  dsimp only [walk,Draw.splitLen]
  gcongr
end CompactFE.Topology
