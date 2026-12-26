module
public import FE.GeneratedWires
public import FE.DirectJobTime
public import FE.MethodTime
public import FE.Instantiate
@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! The cutoff and the public gate count determine which compiler to
use. The choice is independent of every filling and of the observer. -/
noncomputable section
namespace CompactFE.Topology
open Dynamic Target Complexity Cryptography AnyInput Filter Shared ThreeXors.Paper Machine Small
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2600000
variable {κ c₀ a₀ z u : ℕ} {O : Obf κ c₀ a₀} {ρ : ℝ} {G : Generator u}
    {α : Type} {e : α → Complexity.Tree} {p : α → ℕ} {i : α → Index}
    {I Y : α → Type} {run : ∀ s, I s → Str (p s) → Y s}
    {F : ∀ s, Program (run s)} {E : ∀ s, Extension κ c₀ (run s)}
variable [∀ s, Coded (I s)] [∀ s, Coded (Y s)] [∀ s, Bits (Y s)]
variable {J : ∀ s, Job κ c₀ (run s)} {M : ∀ s, Method κ c₀ (run s)}
    {t : ℕ} {β : Type} {d : β → Complexity.Tree} {φ : β → α}

def fitsAt {p : ℕ} {I Y : Type} {run : I → Str p → Y} (F : Program run) (t a : ℕ) :=
  t ≤ a ∧ Nat.clog 2 (F.n + querySize F.f) ≤ a

def Above (G : Generator u) (O : Obf κ c₀ a₀) (t : ℕ) :=
  ∀ a ≥ t, ∀ {p : ℕ} {I Y : Type} {run : I → Str p → Y} (F : Program run),
    0 < p → p ≤ 2*a → F.n + querySize F.f ≤ 2^a →
    ∃ E : Extension κ c₀ run, Generated G O a E F

theorem above (hk : 0 < κ) (hu : 0 < u) (ob : ObfuscationWorks κ c₀ a₀ z O) :
    ∃ (G : Generator u) (t : ℕ), Above G O t := by
  obtain ⟨G⟩ := generator u
  exact ⟨G,eventually_atTop.1 (generated G hk hu ob)⟩

def Fits (F : ∀ s, Program (run s)) (i : α → Index) (t u : ℕ) (s : α) :=
  fitsAt (F s) t (a u (i s))

structure Combined (G : Generator u) (O : Obf κ c₀ a₀) (i : α → Index)
    (F : ∀ s, Program (run s)) (J : ∀ s, Job κ c₀ (run s))
    (M : ∀ s, Method κ c₀ (run s)) (t : ℕ) : Prop where
  direct : ∀ s, ¬Fits F i t u s → M s = .direct (J s)
  expand : ∀ s, Fits F i t u s →
    ∃ E, M s = .expanded E ∧ Generated G O (a u (i s)) E (F s)

omit [∀ s, Coded (I s)] [∀ s, Coded (Y s)] [∀ s, Bits (Y s)] in
theorem combine (h : Above G O t) (i : α → Index) (F : ∀ s, Program (run s))
    (J : ∀ s, Job κ c₀ (run s)) (pos : ∀ s, 0 < p s) (fits : ∀ s, p s ≤ b u (i s)) :
    ∃ M, Combined G O i F J M t := by
  have one (s) : ∃ m : Method κ c₀ (run s), (¬Fits F i t u s → m = .direct (J s)) ∧
      (Fits F i t u s → ∃ E, m = .expanded E ∧ Generated G O (a u (i s)) E (F s)) := by
    by_cases ok : Fits F i t u s
    · have cap := (Nat.le_pow_clog (by decide : 1 < 2) _).trans
        (Nat.pow_le_pow_right (by decide) ok.2)
      obtain ⟨E,k⟩ := h _ ok.1 _ (pos s) (fits s) cap
      exact ⟨.expanded E,fun no => (no ok).elim,fun _ => ⟨E,rfl,k⟩⟩
    · exact ⟨.direct (J s),fun _ => rfl,fun yes => (ok yes).elim⟩
  choose M hd he using one
  exact ⟨M,hd,he⟩

theorem fits_time (t u : ℕ) (hi : PTime e i) (hF : PublicTopology e F) :
    PDec e (Fits F i t u) := by
  have A := Machine.short (dims hi u false).1
  have B := hF.1.addNat ((show PTime e (fun s => (F s).f.2.1) from (PTree.snd hF.2.1).fst).addNat
    (show PTime e (fun s => (F s).f.1) from PTree.fst hF.2.1))
  unfold Fits fitsAt
  exact (PDec.leNat (.const t) A).and (PDec.leNat ((PTime.const 2).clog B) A)

theorem Combined.scale (h : Combined G O i F J M t)
    (jd : Direct e a₀ (fun s => Construction.power u (i s)) J) (fits : ∀ s, p s ≤ b u (i s)) (s) :
    (M s).scale (Construction.scale u (i s)) (b u (i s)) := by
  by_cases ok : Fits F i t u s
  · obtain ⟨E,he,gen⟩ := h.expand _ ok
    rw [he]; exact gen.size.fail
  · rw [h.direct _ ok]
    exact ⟨jd.accuracy _,(jd.arity _).le.trans (fits s)⟩

omit [∀ s, Coded (I s)] [∀ s, Coded (Y s)] [∀ s, Bits (Y s)] in
theorem Combined.built (h : Combined G O i F J M t) {s : α}
    (ht : t ≤ a u (i s)) (hw : (F s).n + querySize (F s).f ≤ 2^a u (i s)) :
    (M s).Built u (a u (i s)) ∧ (M s).PrintSize O (a u (i s)) := by
  obtain ⟨E,he,gen⟩ := h.expand s ⟨ht,Nat.clog_le_of_le_pow hw⟩
  rw [he]
  exact ⟨⟨F s,gen.size⟩,gen.cost⟩

end CompactFE.Topology
