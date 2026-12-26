module
public import FE.PriceCap
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A choice of the same families with a polynomial public program
length bound for every index, including those outside the range used
for the security reduction. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Shared Complexity Cryptography Filter ThreeXors.Paper Topology Core
open scoped Classical
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 4200000
variable {κ c₀ a₀ z u w p x k : ℕ} {sel : Bool} {ρ : ℝ} {I : Type} {run : I → Str x → Lbl k}

theorem finite_sender (s : Setting κ c₀) (h : 0 < x) (v : ℕ) (hv : 2^x ≤ v)
    (O : Obf κ c₀ a₀) (run : I → Str x → Lbl k) :
    ∃ J : Job κ c₀ run, Nat.clog 2 (6*(2*x)) ≤ J.p.m ∧ J.p.l ≤ 2*x ∧
      (J.print O).width ≤ reserveLength s a₀ x k v := by
  let T := 2^x*(x+2*(1+k))
  let P := parametersFor s (Nat.clog 2 (6*(2*x))) x (max T (1+k))
  have H (i) : HasCirc (run i) T := by
    apply (HasCirc.table _).mono
    simp [T,Lbl,Str,F2,ZMod.card]
  let J := Job.fromSize (run := run) P h (by simp [P,parametersFor])
    (by simp [P,parametersFor,Lbl]) (fun i => (H i).mono (le_max_left _ _))
  exact ⟨J,(le_max_right _ _).trans (le_max_left _ _),by change x ≤ 2*x; omega,
    direct_length s x k v hv⟩

theorem sender_with_width (s : Setting κ c₀) {t : ℕ} (ht : ∀ a ≥ t, Compiles κ c₀ u a)
    (sel : Bool) (O : Obf κ c₀ a₀) (i : Index) :
    ∃ M : Method κ c₀ (body u sel i).seed, M.scale (scale u i) (b u i) ∧
    (t ≤ a u i → sendBound (shortDim u i) (longDim u sel i) ≤ 2^a u i → M.Built u (a u i)) ∧
    (M.print O).width ≤ pubCap s a₀ t u i.1 (size sel i) := by
  have ha : 0 < a u i := (shortDraw u i).bits
  have eq : dim u (size sel i+2) = longDim u sel i := by
    unfold longDim size; split <;> rfl
  let W := sendBound (shortDim u i) (longDim u sel i)
  by_cases ok : t ≤ a u i ∧ W ≤ 2^a u i
  · obtain ⟨F,hF⟩ := sender_bound (u := u) (sel := sel) i
    obtain ⟨E,hE⟩ := ht _ ok.1 F ha (show a u i ≤ 2*a u i by omega) (hF.le.trans ok.2)
    refine ⟨.expanded E,hE.fail,fun _ _ => ⟨F,hE⟩,?_⟩
    unfold pubCap
    rw [eq]
    exact (expanded_length hE O hF.le).trans (Nat.le_add_right _ _)
  · have hv : 2^a u i ≤ 2^t+W := by
      by_cases h : a u i < t
      · exact (Nat.pow_le_pow_right (by decide) h.le).trans (Nat.le_add_right _ _)
      · exact (le_of_not_ge (fun e => ok ⟨le_of_not_gt h,e⟩)).trans (Nat.le_add_left _ _)
    obtain ⟨J,hm,hl,hw⟩ := finite_sender s ha _ hv O (body u sel i).seed
    refine ⟨.direct J,⟨hm,hl⟩,fun a b => (ok ⟨a,b⟩).elim,?_⟩
    unfold pubCap
    rw [eq]
    exact hw.trans (Nat.le_add_left _ _)

def Narrow (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀) :=
  D.Built ∧ ∃ c, ∀ i, (D.family O).width i ≤ allowance sel c i

theorem narrow (hk : 0 < κ) (O : Obf κ c₀ a₀) (hr : 0 < ρ) (hr' : ρ < 1)
    (hu : 2 < (u:ℝ)*ρ) (sel : Bool) : ∃ D : Construction κ c₀ u sel, D.Narrow O := by
  obtain ⟨s⟩ := settings_exist κ c₀
  obtain ⟨t,ht⟩ := eventually_atTop.1
    (show ∀ᶠ a in atTop, Compiles κ c₀ u a from Topology.compile hk c₀ u)
  choose P hP using sender_with_width s ht sel O
  choose R hR using reader_bound (u := u) (sel := sel)
  have ha (i : Index) : 0 < a u i := (shortDraw u i).bits
  choose K hK using fun i f => select_method s (R i f) (a u i) u
    (show 0 < 2*a u i by have := ha i; omega) le_rfl
  let D : Construction κ c₀ u sel := ⟨shortDraw u,longDraw u sel,P,K⟩
  obtain ⟨d,hd⟩ := polynomial_cap s a₀ t hr hr' hu
  refine ⟨D,⟨⟨fun _ => rfl,fun _ => rfl⟩,⟨fun i => (hP i).1,fun i f => (hK i f).1⟩,?_⟩,
    d,fun i => (hP i).2.2.trans (hd _ _ (by unfold size; split <;> omega))⟩
  intro c
  filter_upwards [(large_a hr hr' hu).eventually (eventually_ge_atTop t),
    fits_all (sel := sel) hr hr' hu c] with l hl h
  intro n hn
  obtain ⟨pub,keys⟩ := h n hn
  exact ⟨(hP _).2.1 hl pub,fun f hf =>
    (hK _ f).2 (ht _ hl) ((hR _ _).le.trans (keys f hf))⟩

end CompactFE.Dynamic.Construction
