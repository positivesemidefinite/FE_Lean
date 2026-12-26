module
public import FE.ReadItems
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A bound on the gate count of each expanded sender. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography Filter Topology Arrays Shared ThreeXors.Paper AnyInput
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {κ c₀ a₀ z u c w x p : ℕ} {O : Obf κ c₀ a₀}
variable {I Y : Type} [Bits Y] {run : I → Str p → Y}

def prices (u x : ℕ) :=
  44 ≤ x ∧ Le (longSeed (dim u (2*x))) (x/4) ∧ Arrays.size (20*(2*x)) ≤ 20*(2*x)

theorem eventually_prices (u : ℕ) : ∀ᶠ x in atTop, prices u x := by
  have large : Tendsto (fun x : ℕ => 20*(2*x)) atTop atTop :=
    tendsto_atTop.2 fun k => by filter_upwards [eventually_ge_atTop k] with x hx using by omega
  filter_upwards [Extension.local_room u,large.eventually (subpower 1)] with x h hs
  rw [pow_one] at hs
  exact ⟨h.1,h.2.1,hs⟩

def jobWork (κ c₀ a₀ u b : ℕ) :=
  2*(20*b+100*(20*b)+20*b+b+priceAt u b+itemLength κ c₀ a₀ (20*b))+12

theorem job_bound (h : prices u x) (P : ObfuscatorParameters κ c₀)
    (sel : Selected P (20*(2*x))) (hl : P.l ≤ 2*x) (ht : P.t = priceAt u (2*x)) :
    Dynamic.work P a₀ ≤ jobWork κ c₀ a₀ u (2*x) := by
  have le := length_eq (a₀ := a₀) sel
  obtain ⟨hw,hj,hm⟩ := sel
  have ij : P.j ≤ 100 * (20*(2*x)) := by
    rw [hj,index]
    exact Nat.mul_le_mul_left _
      ((show (Arrays.unit (20*(2*x)))^11 ≤ Arrays.size (20*(2*x)) from Nat.lt_two_pow_self.le).trans h.2.2)
  have := h.2.2
  unfold Dynamic.work jobWork
  omega

def expandedWork (κ c₀ a₀ u c w x : ℕ) :=
  let d := dim u (2*x)
  let k := longSeed d
  let G := w+2+((w+(w+2))+w)
  GC.readPrice G w k (2*x*((k+k)*Interval.rawGates d)) +
    wiresAt w k * (jobWork κ c₀ a₀ u (2*x))^c

def EvalBound (O : Obf κ c₀ a₀) (c : ℕ) :=
  ∀ P : ObfuscatorParameters κ c₀, HasCirc (Function.uncurry fun w => (O P w).eval) (Dynamic.work P a₀ ^ c)

theorem expanded_bound (ob : EvalBound O c) (h : prices u x)
    {E : Extension κ c₀ run} {F : Program run} (e : Realizes E F u x)
    (hw : F.n + querySize F.f ≤ w) (wire : ∀ j, Wired (E.jobs j)) (read : IsProj E.read) :
    HasCirc (Function.uncurry (E.print O).eval) (expandedWork κ c₀ a₀ u c w x) := by
  have clocks (j) := (ob (E.jobs j).p).mono (Nat.pow_le_pow_left (job_bound (a₀ := a₀) h _
    (by rw [← e.exponent]; exact e.inner j) ((e.parameters j).1.le.trans e.input) (e.parameters j).2) c)
  have H : HasCirc (fun v : Stretch.State E.d => raw E.draw.sampler v.1 v.2)
      (Interval.rawGates E.d) := by
    rw [e.sampler]; exact Interval.raw_cost E.pos (by rw [e.dimension]; exact ⟨_,rfl⟩)
  have C := E.draw.expand_cost (Str (longSeed E.d) × Str (longSeed E.d)) H
  have B := E.draw.indexed_cost (Pke.Garble.Pads (longSeed E.d) (GC.Nodes (E.n+2) E.f.1 E.f.2.1)) E.j C
  have hd := depth_le E.f h.1 e.topology (by rw [e.dimension]; exact h.2.1 : Le (longSeed E.d) (x/4))
  have hs : E.n + querySize E.f ≤ w := by rw [e.gates,e.shape]; exact hw
  have hc : E.count ≤ wiresAt w (longSeed E.d) := message_size _ _ _ hs
  have hn : Dynamic.nodes E.f ≤ w+2+((w+(w+2))+w) := by
    simp only [Dynamic.nodes,GC.Nodes,Fintype.card_fin,Fintype.card_sum]
    unfold querySize at hs; omega
  have ho : E.f.1 ≤ w := by unfold querySize at hs; omega
  apply (evaluate_items E wire read clocks B).mono
  unfold expandedWork
  rw [← e.dimension]
  simp only [Draw.splitLen,len_prod,len_fun,Fintype.card_fin,len_F2,mul_one]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ hc)
  unfold GC.readPrice
  gcongr

end CompactFE.Dynamic.Construction
