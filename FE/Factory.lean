module
public import FE.Assembly
public import FE.Residue
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The finite sampler is sufficient for the correctness theorem, which
has no running-time or indistinguishability hypothesis. The default table
compiler here is used only for that theorem. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography ThreeXors.Paper
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 2400000
variable {κ c₀ : ℕ} {u : ℚ} {sel : Bool} {I Y : Type}
variable [Bits Y] [AddCommGroup Y] [LinearBits Y]

def draw {d : ℕ} (hd : 0 < d) (hp : ∃ j : ℕ, 1 ≤ j ∧ d = 4^j) : Draw d where
  sampler := Interval.sampler hd
  fits := by obtain ⟨j,hj,rfl⟩ := hp; exact fits j hj
  bits := by unfold shortSeed coins; omega

theorem draw_good {d : ℕ} (hd : 0 < d) (hp : ∃ j : ℕ, 1 ≤ j ∧ d = 4^j) :
    Accurate hd (draw hd hp) := Interval.residue_good hd

def shortDraw (u : ℚ) (i : Index) : Draw (shortDim u i) :=
  draw (sp u i) ⟨_,le_max_left _ _,rfl⟩

def longDraw (u : ℚ) (sel : Bool) (i : Index) : Draw (longDim u sel i) :=
  draw (lp u sel i) ⟨_,le_max_left _ _,rfl⟩

def parametersFor (s : Setting κ c₀) (m l t : ℕ) : ObfuscatorParameters κ c₀ where
  toSetting := s
  m := max (max c₀ m) (Nat.clog 2 (max l t))
  isScale := (le_max_left _ _).trans (le_max_left _ _)
  l := l
  t := t
  small := by
    have le : max l t ≤ 2 ^ max (max c₀ m) (Nat.clog 2 (max l t)) :=
      (Nat.le_pow_clog (by decide : 1 < 2) _).trans
        (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    exact ⟨(le_max_left _ _).trans le,(le_max_right _ _).trans le⟩

theorem makeJob (s : Setting κ c₀) (m : ℕ) {l t : ℕ}
    (hl : 0 < l) (run : I → Str l → Y) (cost : ∀ i, HasCirc (run i) t) :
    ∃ j : Job κ c₀ run, m ≤ j.p.m ∧ j.p.l = l ∧ j.p.t = max t (len Y) := by
  let p := parametersFor s m l (max t (len Y))
  have ineq : len (Str l) ≤ p.l := by simp [Str,p,parametersFor]
  exact ⟨Job.fromSize p hl ineq (le_max_right _ _)
    (fun i => (cost i).mono (le_max_left _ _)),
    (le_max_right _ _).trans (le_max_left _ _),rfl,rfl⟩

theorem finiteJob (s : Setting κ c₀) (m : ℕ) {l : ℕ} (hl : 0 < l) (run : I → Str l → Y) :
    ∃ j : Job κ c₀ run, m ≤ j.p.m ∧ j.p.l = l := by
  obtain ⟨j,hj,h,_⟩ := makeJob s m hl run (fun i => HasCirc.table (run i))
  exact ⟨j,hj,h⟩

theorem exists_scaled (s : Setting κ c₀) (u : ℚ) (sel : Bool) :
    ∃ D : Construction κ c₀ u sel, D.Scales ∧
      (∀ i, Accurate (sp _ _) (D.short i)) ∧ (∀ i, Accurate (lp _ _ _) (D.long i)) := by
  let C := fun i : Index => make (shortDraw u i) (longDraw u sel i) i.2 i.1
  have ha (i : Index) : 0 < a u i := (shortDraw u i).bits
  have hb (i : Index) : 0 < b u i := Nat.mul_pos (by decide) (ha i)
  choose P hP using fun i => finiteJob s (scale u i) (ha i) (C i).seed
  choose K hK using fun i f => finiteJob s (scale u i) (hb i) ((C i).reader f)
  let D : Construction κ c₀ u sel := ⟨shortDraw u,longDraw u sel,fun i => .direct (P i),fun i f => .direct (K i f)⟩
  refine ⟨D,⟨?_,?_⟩,fun i => draw_good (sp u i) ⟨_,le_max_left _ _,rfl⟩,fun i => draw_good (lp u sel i) ⟨_,le_max_left _ _,rfl⟩⟩
  · intro i
    change scale u i ≤ (P i).p.m ∧ (P i).p.l ≤ b u i
    exact ⟨(hP i).1,(hP i).2.le.trans (by unfold b; omega)⟩
  · intro i f
    change scale u i ≤ (K i f).p.m ∧ (K i f).p.l ≤ b u i
    exact ⟨(hK i f).1,(hK i f).2.le⟩

end CompactFE.Dynamic.Construction
