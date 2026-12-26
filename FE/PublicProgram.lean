module
public import FE.EvalCap
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Choose a single family with certified item printers and public
seed evaluation for every index, without placing an a priori bound
on circuit length or query count. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Shared Complexity Cryptography Filter ThreeXors.Paper Topology Core
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 4200000
variable {κ c₀ a₀ z u w p x k : ℕ} {sel : Bool} {ρ : ℝ} {I : Type} {run : I → Str x → Lbl k}


variable {O : Obf κ c₀ a₀}
theorem sender_print {r : ℕ} (ev : EvalBound O r) (s : Setting κ c₀) {t : ℕ} (ht : ∀ a ≥ t, Produces O u a)
    (pr : ∀ a ≥ t, prices u a) (sel : Bool) (i : Index) :
    ∃ M : Method κ c₀ (body u sel i).seed, M.scale (scale u i) (b u i) ∧
    (t ≤ a u i → sendBound (shortDim u i) (longDim u sel i) ≤ 2^a u i → M.Built u (a u i) ∧ M.PrintSize O (a u i)) ∧
    (M.print O).width ≤ pubCap s a₀ t u i.1 (size sel i) ∧
    HasCirc (Function.uncurry (M.print O).eval) (evalCap s a₀ r t u i.1 (size sel i)) := by
  have ha : 0 < a u i := (shortDraw u i).bits
  have eq : dim u (size sel i+2) = longDim u sel i := by
    unfold longDim size; split <;> rfl
  let W := sendBound (shortDim u i) (longDim u sel i)
  by_cases ok : t ≤ a u i ∧ W ≤ 2^a u i
  · obtain ⟨F,read,hF⟩ := sender_wired (u := u) (sel := sel) i
    obtain ⟨E,hE,cost,wire,out⟩ := ht _ ok.1 F ha (show a u i ≤ 2*a u i by omega) (hF.le.trans ok.2)
    refine ⟨.expanded E,hE.fail,fun _ _ => ⟨⟨F,hE⟩,cost⟩,?_,?_⟩
    · unfold pubCap
      rw [eq]
      exact (expanded_length hE O hF.le).trans (Nat.le_add_right _ _)
    · unfold evalCap
      rw [eq]
      exact (expanded_bound ev (pr _ ok.1) hE hF.le wire (out read)).mono (Nat.le_add_right _ _)
  · have hv : 2^a u i ≤ 2^t+W := by
      by_cases h : a u i < t
      · exact (Nat.pow_le_pow_right (by decide) h.le).trans (Nat.le_add_right _ _)
      · exact (le_of_not_ge (fun e => ok ⟨le_of_not_gt h,e⟩)).trans (Nat.le_add_left _ _)
    obtain ⟨J,hm,hl,hw,he⟩ := finite_wired s ha hv ev (body u sel i).seed
    refine ⟨.direct J,⟨hm,hl⟩,fun a b => (ok ⟨a,b⟩).elim,?_,?_⟩
    · unfold pubCap
      rw [eq]
      exact hw.trans (Nat.le_add_left _ _)
    · unfold evalCap
      rw [eq]
      exact he.mono (Nat.le_add_left _ _)


def Costed (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀) :=
  D.Narrow O ∧ D.PrinterCost O ∧ D.EvaluationCost O

theorem with_printers (hk : 0 < κ) (ob : ObfuscationWorks κ c₀ a₀ z O)
    (hr : 0 < ρ) (hr' : ρ < 1) (hu : 2 < (u:ℝ)*ρ) (sel : Bool) :
    ∃ D : Construction κ c₀ u sel, D.Costed O := by
  obtain ⟨s⟩ := settings_exist κ c₀
  have pos : 0 < u := Nat.pos_of_ne_zero (fun e => by norm_num [e] at hu)
  obtain ⟨r,hrun⟩ := circuits_of_provider ob
  have ev : EvalBound O r := fun P => (hrun P).2
  obtain ⟨t,ht⟩ := eventually_atTop.1
    ((show ∀ᶠ a in atTop, Produces O u a from Topology.compile_joint hk pos ob).and (eventually_prices u))
  choose P hP using sender_print ev s (fun a h => (ht a h).1) (fun a h => (ht a h).2) sel
  choose R hR using reader_bound (u := u) (sel := sel)
  have ha (i : Index) : 0 < a u i := (shortDraw u i).bits
  choose K hK using fun i f => choose_print O s (R i f) (a u i) u
    (show 0 < 2*a u i by have := ha i; omega) le_rfl
  let D : Construction κ c₀ u sel := ⟨shortDraw u,longDraw u sel,P,K⟩
  obtain ⟨d,hd⟩ := polynomial_cap s a₀ t hr hr' hu
  obtain ⟨b,hb⟩ := evaluation_cap s a₀ r t hr hr' hu
  refine ⟨D,⟨⟨⟨fun _ => rfl,fun _ => rfl⟩,⟨fun i => (hP i).1,fun i f => (hK i f).1⟩,?_⟩,
    d,fun i => (hP i).2.2.1.trans (hd _ _ (by unfold size; split <;> omega))⟩,?_,
    b,fun i => (hP i).2.2.2.mono (hb _ _ (by unfold size; split <;> omega))⟩
  all_goals
    intro c
    filter_upwards [(large_a hr hr' hu).eventually (eventually_ge_atTop t),
      fits_all (sel := sel) hr hr' hu c] with l hl h
    intro n hn
    obtain ⟨pub,keys⟩ := h n hn
  · exact ⟨((hP (l,n)).2.1 hl pub).1,fun f hf =>
      ((hK (l,n) f).2 (ht _ hl).1 ((hR _ _).le.trans (keys f hf))).1⟩
  · exact ⟨((hP (l,n)).2.1 hl pub).2,fun f hf =>
      ((hK (l,n) f).2 (ht _ hl).1 ((hR _ _).le.trans (keys f hf))).2⟩

end CompactFE.Dynamic.Construction
