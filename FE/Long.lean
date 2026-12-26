module
public import FE.Stretch
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The second generator in §2.2, followed by arbitrary-length expansion.
The statistical construction of the error tape does not imply the
circuit bound required by the expansion theorem. -/
noncomputable section
namespace CompactFE.Stretch
open Cryptography Complexity Filter
open scoped Classical
variable {X Y M : Type} [Bits X] [Bits Y] [AddCommGroup X] [AddCommGroup Y]
  [LinearBits X] [LinearBits Y] [Finite X] [Finite Y]
variable {a d r c S B : ℕ} {ε : ℝ}

theorem projection (h : len Y ≤ len X) : ∃ f : X → Y, IsProj f ∧ law f = unif Y := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Idx Y) ≤ Fintype.card (Idx X)
    from by simpa only [card_idx] using h)
  let g := fun x : X => fun i => bit (e i) x
  have hg : law g = unif _ :=
    (law_comp (law_bijective (bitsEquiv X).bijective)
      (fun z i => z (e i))).trans (law_restrict e.injective)
  refine ⟨fun x => (bitsEquiv Y).symm (g x),?_,
    (law_comp hg _).trans (law_bijective (bitsEquiv Y).symm.bijective)⟩
  intro j
  simp only [bit_bitsEquiv_symm]
  exact bit_mem_inputs (e j)

theorem split_exists (a : ℕ) :
    ∃ f : Str (2*a) → Str a × Str a, IsProj f ∧ law f = unif _ :=
  projection (by simp only [Str,len_prod,len_fun,Fintype.card_fin,len_F2,mul_one,two_mul]; exact le_rfl)

abbrev State (d : ℕ) := PublicMatrix d × Str (shortSeed d)

def initial (d : ℕ) : Str (longSeed d) ≃ State d := Fintype.equivOfCardEq (by
  change Fintype.card (Str (longSeed d)) = Fintype.card (PublicMatrix d × Str (shortSeed d))
  rw [Fintype.card_prod,Fintype.card_pi_const,Fintype.card_pi_const,ZMod.card]
  have e : Fintype.card (PublicMatrix d) = ((modulus d)^d)^samples d := by
    change Fintype.card (Fin (samples d) → Fin d → ZMod (modulus d)) = _
    rw [Fintype.card_pi_const,Fintype.card_pi_const,ZMod.card]
  rw [e,longSeed,modulus,pow_add,← pow_mul,← pow_mul]
  congr 2
  ring)

def rearrange (split : Str (2*a) → Str a × Str a) (z : M × Str (2*a)) :=
  ((split z.2).1,z.1,(split z.2).2)

theorem rearrange_uniform [Finite M] [Nonempty M] {split : Str (2*a) → Str a × Str a}
    (h : law split = unif _) : law (rearrange (M := M) split) = unif _ := by
  let e : M × (Str a × Str a) ≃ Str a × (M × Str a) := ⟨fun z => (z.2.1,z.1,z.2.2),fun z => (z.2.1,z.1,z.2.2),fun _ => rfl,fun _ => rfl⟩
  have hu : (law fun z : M × Str (2*a) => (z.1,split z.2)) = unif _ := by
    rw [law_pair (fun x : M => x) split,law_id,h,unif_prod_unif]
  exact (law_comp hu e).trans (law_bijective e.bijective)

theorem one_block (hd : 0 < d) (hard : (experiment d hd).DecisionHard B ε)
    (fits : 2*shortSeed d ≤ samples d*ell d) :
    ∃ g : State d → Str (shortSeed d) × State d,
      Pseudorandom (law g) B (samplingLoss d + ε) := by
  obtain ⟨f,h⟩ := public_generator hd hard fits
  obtain ⟨split,hw,hu⟩ := split_exists (shortSeed d)
  let g := fun z : State d => rearrange split (z.1,generator fits f z.1 z.2)
  have w : IsProj (rearrange (M := PublicMatrix d) split) :=
    (hw.comp IsProj.id.snd).fst.prodMk (IsProj.id.fst.prodMk (hw.comp IsProj.id.snd).snd)
  refine ⟨g,?_⟩
  have t := h.map_proj w
  rw [unif_prod_unif] at t
  unfold Pseudorandom g
  rw [law_prod, ← rearrange_uniform (M := PublicMatrix d) hu]
  exact t

theorem long_output {g : State d → Str (shortSeed d) × State d}
    (hg : Pseudorandom (law g) B ε) (hc : HasCirc g c)
    (room : S + r*c ≤ B) (size : len Y ≤ r*shortSeed d) :
    ∃ out : Str (longSeed d) → Y, Pseudorandom (law out) S (r*ε) := by
  obtain ⟨p,hp,u⟩ := projection (X := Fin r → Str (shortSeed d)) (Y := Y)
    (by simpa only [Str,len_fun,Fintype.card_fin,len_F2,mul_one] using size)
  refine ⟨fun z => p (stream g r (initial d z)),?_⟩
  rw [law_equiv (initial d) (fun w => p (stream g r w))]
  exact (expand hg hc room p hp u).1

theorem step_from_lwe {ρ : ℝ} (h : Assumption21 ρ) :
    ∀ᶠ i : ℕ in atTop,
    ∃ g : State (4^i) → Str (shortSeed (4^i)) × State (4^i),
      Pseudorandom (law g) (2^level ρ (4^i))
        (samplingLoss (4^i) + 1/(2:ℝ)^level ρ (4^i)) := by
  filter_upwards [h,eventually_ge_atTop 1] with i hi hi'
  exact one_block (by positivity) hi (fits i hi')
end CompactFE.Stretch
