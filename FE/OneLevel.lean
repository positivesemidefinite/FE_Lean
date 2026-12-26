module
public import FE.Merge
public import ThreeXors.Pads.TwoPartDecomposition.MasksAndLookupMatrices
public import ThreeXors.Pads.TwoPartDecomposition.SeparatingTwoStrings
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! # A merge of 2^j pointers

In *Three XORs*, two bilinear maps B and B' make a referee (`IsFRef`) if any function of a pointer t and of some blocks
u can be split between the referee and players who each miss one block. The referee is shown only w + B t u and w' k +
B' (u k) (t, w), for offsets w and w' that the players know. Here each pointer gets a team of blocks, and the strings
for all pointers are added up. The other pointers then supply the offsets. We repeat the construction in order to record
that the digest is linear. -/

noncomputable section
namespace CompactFE.Modular
open Pke Finset Function LearningDnf

variable {I J K L L' : Type} (B : (I → F2) →ₗ[F2] (K × J → F2) →ₗ[F2] (L → F2))
  (B' : (J → F2) →ₗ[F2] (I ⊕ L → F2) →ₗ[F2] (L' → F2)) {j : ℕ}

/-- The bits of the blocks that belong to pointer g. -/
def teamBits (y : V j × K → J → F2) (g : V j) : K × J → F2 := fun p => y (g, p.1) p.2

/-- One linear digest determines, for every pointer c, the referee's strings for c, with offsets that ignore the team of
c. -/
theorem exists_digest (j : ℕ) : ∃ digest : (V j × K → J → F2) → (V j → I → F2) →ₗ[F2] L ⊕ K × Option (Fin j) × L' → F2,
    ∀ c, ∃ decode : (L ⊕ K × Option (Fin j) × L' → F2) → (L → F2) × (K → L' → F2),
    ∀ x, ∃ offset : (V j × K → J → F2) → (L → F2) × (K → L' → F2), (∀ k, Ignores (c, k) offset) ∧
      ∀ y, decode (digest y x) = ((offset y).1 + B (x c) (teamBits y c),
        fun k => (offset y).2 k + B' (y (c, k)) (Sum.elim (x c) (offset y).1)) := by
  classical
  -- The weights keep all summands (c, h), and cancel the summands (g, c) with g ≠ c.
  obtain ⟨co, ev, own, other⟩ := LocalGenerators.exists_theta j
  let part (x : V j → I → F2) (y : V j × K → J → F2) (g h : V j) : I ⊕ L → F2 :=
    if g = h then Sum.elim (x g) 0 else Sum.elim 0 (B (x h) (teamBits y h))
  let Z (x : V j → I → F2) (y : V j × K → J → F2) (k : K) (o : Option (Fin j)) : L' → F2 :=
    ∑ g, ∑ h, co g h o • B' (y (g, k)) (part x y g h)
  let digest (y : V j × K → J → F2) (x : V j → I → F2) : L ⊕ K × Option (Fin j) × L' → F2 :=
    Sum.elim (∑ h, B (x h) (teamBits y h)) fun p => Z x y p.1 p.2.1 p.2.2
  have additive (y x x') : digest y (x + x') = digest y x + digest y x' := by
    have part_add (g h : V j) : part (x + x') y g h = part x y g h + part x' y g h := by
      funext p
      by_cases e : g = h <;> cases p <;> simp [part, e]
    funext p
    cases p <;> simp [digest, Z, part_add, mul_add, sum_add_distrib]
  refine ⟨fun y => (AddMonoidHom.mk' (digest y) (additive y)).toZModLinearMap 2, fun c =>
    ⟨fun d => (fun l => d (.inl l), fun k => ∑ o, ev c o • fun l => d (.inr (k, o, l))), fun x =>
    ⟨fun y => (∑ h ∈ univ.erase c, B (x h) (teamBits y h),
      fun k => ∑ g ∈ univ.erase c, ∑ h ∈ univ.erase c, (∑ o, ev c o * co g h o) • B' (y (g, k)) (part x y g h)),
    fun k y y' same => ?_, fun y => Prod.ext (sum_erase_add _ _ (mem_univ c)).symm (funext fun k => ?_)⟩⟩⟩
  · have blocks (h : V j) (ne : h ≠ c) (k' : K) : y (h, k') = y' (h, k') := same _ fun e => ne (Prod.mk.inj e).1
    have teams (h : V j) (ne : h ≠ c) : teamBits y h = teamBits y' h := funext fun p => by simp only [teamBits, blocks h ne]
    refine Prod.ext (sum_congr rfl fun h hh => by rw [teams h (ne_of_mem_erase hh)])
      (funext fun k' => sum_congr rfl fun g hg => sum_congr rfl fun h hh => ?_)
    simp only [part, blocks g (ne_of_mem_erase hg), teams h (ne_of_mem_erase hh)]
  · have parts : ∑ h, part x y c h = Sum.elim (x c) (∑ h ∈ univ.erase c, B (x h) (teamBits y h)) := by
      rw [← sum_erase_add _ _ (mem_univ c), sum_congr rfl fun h hh => if_neg (ne_of_mem_erase hh).symm]
      funext p
      cases p <;> simp [part, Finset.sum_apply]
    have expand : ∑ o, ev c o • Z x y k o = ∑ g, ∑ h, (∑ o, ev c o * co g h o) • B' (y (g, k)) (part x y g h) := by
      simp only [Z, smul_sum, sum_smul, smul_smul]
      rw [sum_comm]
      exact sum_congr rfl fun g _ => sum_comm
    refine expand.trans ((sum_erase_add _ _ (mem_univ c)).symm.trans (congrArg₂ (· + ·) (sum_congr rfl fun g hg => ?_) ?_))
    · rw [← sum_erase_add _ _ (mem_univ c), other c g (ne_of_mem_erase hg), zero_smul, add_zero]
    · simp only [own, one_smul]
      rw [← map_sum, parts]

open Pke.NormalForm.Retire LearningDnf
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable [Fintype K] [DecidableEq K] {B B'} {q : ℕ}

theorem merge_of_referee (referee : RingRef q B B') (j : ℕ) :
    Nonempty (Merge q (V j) (I → F2) (V j × K) (J → F2)
      (L ⊕ K × Option (Fin j) × L' → F2)) := by
  classical
  obtain ⟨digest,decodes⟩ := exists_digest B B' j
  refine ⟨digest,?_⟩
  intro c S
  obtain ⟨decode, decodes⟩ := decodes c
  let rest (y : V j × K → J → F2) : V j × K → J → F2 := fun b => if b.1 = c then 0 else y b
  choose Φ₀ Φ₁ split using fun s : V j × K → J → F2 =>
    referee fun t u => S t fun b => if b.1 = c then fun r => u (b.2, r) else s b
  refine ⟨fun y d => Φ₀ (rest y) (teamBits y c,decode d),fun x => ?_⟩
  obtain ⟨offset, blind, decoded⟩ := decodes x
  refine ⟨fun b y => if b.1 = c then
    Φ₁ (rest y) b.2 (x c, (offset y).1, (offset y).2,fun p => if p.1 = b.2 then 0 else teamBits y c p)
    else 0, ?_,fun y => ?_⟩
  · rintro ⟨c', k⟩ y y' same
    refine ite_congr rfl ?_ fun _ => rfl
    rintro (rfl : c' = c)
    have others : rest y = rest y' := funext fun b => ite_congr rfl (fun _ => rfl) fun ne => same b fun e => ne (e ▸ rfl)
    have eq : (fun p : K × J => if p.1 = k then 0 else teamBits y c' p) =
        (fun p => if p.1 = k then 0 else teamBits y' c' p) :=
      funext fun p => ite_congr rfl (fun _ => rfl) fun ne =>
        congrFun (same (c', p.1) fun e => ne (Prod.mk.inj e).2) p.2
    rw [others,blind k same,eq]
  · have whole : (fun b : V j × K => if b.1 = c then fun r => teamBits y c (b.2, r) else rest y b) = y := funext fun b => by
      obtain ⟨c', k⟩ := b
      by_cases e : c' = c <;> simp [rest, teamBits, e]
    have e := split (rest y) ⟨x c,teamBits y c,(offset y).1,(offset y).2⟩
    beta_reduce at e ⊢
    rw [whole] at e
    rw [Fintype.sum_prod_type,sum_eq_single c (fun c' _ ne => by simp [ne]) (absurd (mem_univ c)),decoded]
    simp only [ite_true]
    exact e

end CompactFE.Modular
