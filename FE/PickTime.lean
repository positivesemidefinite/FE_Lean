module
public import FE.Timings
public import FE.Choice
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The selected obfuscator scales use a minimum. Its comparison
procedure never materializes the doubly exponential threshold. -/
noncomputable section
namespace CompactFE.Machine
open Target Complexity Cryptography Filter Shared Arrays
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 2700000
variable {α : Type} {e : α → Complexity.Tree} {d : α → ℕ}

theorem polynomial {f : ℕ → ℕ} (h : PolyBounded f) (ht : PTime e d) :
    PBound e fun x => f (d x) := by
  obtain ⟨k,hk⟩ := h
  exact ((ht.powConst k).addNat (.const k)).pbound.of_le (fun _ => hk _)

theorem comparison (t n : ℕ) :
    pick t ≤ n ↔ Nat.clog 2 t ≤ n*(2^n)^11 := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  change pick t ≤ n ↔ t ≤ edge n
  constructor
  · intro hn; apply (Arrays.fits t).trans; unfold edge; gcongr <;> decide
  · exact fun h => le_of_not_gt fun g => (prior g).not_ge h

@[ptime] theorem minimum (h : PTime e d) :
    PTime e (fun x => pick (d x)) := by
  have P : PDec (ext e fun _ => ℕ) fun p => Nat.clog 2 (d p.1) ≤ p.2*(2^p.2)^11 := by
    exact .leBinary (((PTime.const 2).clog h.weaken).btime)
      (PTime.var.btime.mulNat (((BTime.const 2).powNat PTime.var).powNat (.const 11)))
  apply PTime.of_pdec_le (P.congr (fun _ => comparison ..))
  apply h.pbound.of_le
  intro i
  apply (comparison _ _).mpr
  exact (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le : d i ≤ 2^d i)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

theorem small_scale : PolyBounded Arrays.size := by
  apply PolyBounded.id.of_eventually_le
  filter_upwards [subpower 1] with i hi
  rwa [pow_one] at hi

@[ptime] theorem unit_time (h : PTime e d) :
    PTime e fun x => Arrays.unit (d x) := by
  refine PTime.powNat (.const 2) (minimum h) ((polynomial small_scale h).of_le fun a => ?_)
  exact (Nat.le_self_pow (by decide : 11 ≠ 0) (Arrays.unit (d a))).trans Nat.lt_two_pow_self.le

@[ptime] theorem size_time (h : PTime e d) :
    PTime e fun x => Arrays.size (d x) :=
  PTime.powNat (.const 2) ((unit_time h).powConst 11) (polynomial (f := Arrays.size) small_scale h)

theorem parameters :
    PolyTime fun t : ℕ => (Arrays.size t, Arrays.index (Arrays.unit t), Arrays.size t) := by
  have h : PTime enc (fun x : ℕ => x) := PTree.self
  exact ((size_time h).pair (((PTime.const 100).mulNat ((unit_time h).powConst 11)).pair (size_time h))).polyTime

end CompactFE.Machine
