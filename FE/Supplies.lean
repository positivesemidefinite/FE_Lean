module
public import FE.Unpack
public import FE.Composition
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Instantiation of all generator hypotheses by two instances of the
same LWE distribution. A circuit for the long sampler and arithmetic
must still meet the stated budget. -/
noncomputable section
namespace CompactFE
open Cryptography Complexity Stretch
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000
variable {d n s o l Q S B c r H : ℕ} {ε : ℝ}

theorem block_with_cost (hd : 0 < d) (hard : (experiment d hd).DecisionHard H ε)
    (size : 2*shortSeed d ≤ samples d*ell d)
    (sample : Str (coins d) → Reply d)
    (close : Close (samplingLoss d) (law sample) ((errors d hd).iid (Fin (samples d))))
    (cost : HasCirc (fun z : State d => raw sample z.1 z.2) c) :
    ∃ g : State d → Str (shortSeed d) × State d,
      Pseudorandom (law g) H (samplingLoss d + ε) ∧ HasCirc g c := by
  obtain ⟨split,hw,hu⟩ := split_exists (shortSeed d)
  let g := fun z : State d => rearrange split (z.1,generator size sample z.1 z.2)
  have w : IsProj (rearrange (M := PublicMatrix d) split) :=
    (hw.comp IsProj.id.snd).fst.prodMk (IsProj.id.fst.prodMk (hw.comp IsProj.id.snd).snd)
  refine ⟨g,?_,w.comp_circ (((IsProj.id.fst.hasCirc (s := 0)).prodMk
    ((wire_bits size).comp_circ cost)).mono (by omega))⟩
  have h := (publicLaw_close hd sample close).indist.trans hard
  have t := h.map_proj ((IsProj.id.fst).prodMk ((wire_bits size).comp IsProj.id.snd))
  have eq : ((unif (PublicMatrix d)).prod (unif (Reply d))).map
      (fun z => (z.1,takeReply size z.2)) = (unif (PublicMatrix d)).prod (unif _) := by
    rw [← uniform_bits size]
    rfl
  change Indist H _ _ (((unif (PublicMatrix d)).prod (unif (Reply d))).map
      (fun z => (z.1,takeReply size z.2))) at t
  rw [eq,unif_prod_unif] at t
  unfold Pseudorandom g
  rw [law_prod, ← rearrange_uniform (M := PublicMatrix d) hu]
  exact t.map_proj w

namespace Concrete

def largest (n k o s : ℕ) :=
  max (len (Str k × Str k)) (max (len (Bundle n k)) (max (len (Tape n k o s))
    (max (len (Lbl k)) (len (Pke.Garble.Pads k (GC.Nodes n o s))))))

/-- The up-front seed lengths do not depend on the functions issued.
The proof can truncate a larger stream to the requested tape length. -/
structure Room (n o s l Q S B c r H t d : ℕ) : Prop where
  tree : S + 1*(r*c) + (1*(2*shortSeed t)+1)*((2*shortSeed t)*(r*c)) ≤ B
  mask : S + Q*(r*c) + Q*(l*(r*c)) ≤ B
  table : S + (2*S+1)*2 ≤ B
  generation : B + r*c ≤ H
  lengths : largest n (longSeed d) o s ≤ r*shortSeed d

abbrev Instance (n o s l t d : ℕ) (U V : Type) :=
  Code n (shortSeed t) (2*shortSeed t) (longSeed d) l o s (PublicMatrix t) U V

variable {t : ℕ} {U V : Type} [Bits U] [Bits V] {γ ζ : ℝ}

omit [Bits U] [Bits V] in
theorem supplies (hn : 2 ≤ n) (ht : 0 < t) (hd : 0 < d)
    (short : (experiment t ht).DecisionHard S γ)
    (long : (experiment d hd).DecisionHard H ζ)
    (tsize : 2*shortSeed t ≤ samples t*ell t) (dsize : 2*shortSeed d ≤ samples d*ell d)
    (f : Str (coins t) → Reply t)
    (hf : Close (samplingLoss t) (law f) ((errors t ht).iid (Fin (samples t))))
    (sample : Str (coins d) → Reply d)
    (close : Close (samplingLoss d) (law sample) ((errors d hd).iid (Fin (samples d))))
    (cost : HasCirc (fun z : State d => raw sample z.1 z.2) c)
    (room : Room n o s l Q S B c r H t d) (base : Instance n o s l t d U V) :
    ∃ (D : Instance n o s l t d U V) (pad : Pad n (longSeed d) o s),
      D.maps = unif _ ∧ D.tag = generator tsize f ∧ Layout D hn pad ∧ Generators D pad S B (r*c) Q
        (samplingLoss t + γ) (r*(samplingLoss d + ζ)) := by
  have htag := specified_generator ht short tsize f hf
  obtain ⟨g,hg,cg⟩ := block_with_cost hd long dsize sample close cost
  have lens := room.lengths
  unfold largest at lens
  simp only [max_le_iff] at lens
  obtain ⟨tree,hTree,cTree⟩ := shaped hg cg room.generation lens.1
  obtain ⟨root,hRoot,cRoot⟩ := shaped hg cg room.generation lens.2.1
  obtain ⟨tape,hTape,cTape⟩ := shaped hg cg room.generation lens.2.2.1
  obtain ⟨out,hOut,cOut⟩ := shaped hg cg room.generation lens.2.2.2.1
  obtain ⟨pad,hPad,_⟩ := shaped hg cg room.generation lens.2.2.2.2
  let D : Instance n o s l t d U V := { base with
    eval := fun F => F.run
    maps := unif _
    tag := generator tsize f
    G := tree
    R := root
    E := fun _ => tape
    P := leaf tree out
    garble := fun F => GC.encode pad (net hn F)
    decode := fun F => GC.decode pad (net hn F) }
  exact ⟨D,pad,rfl,rfl,⟨rfl,rfl,rfl⟩,⟨htag,hTree,hRoot,fun _ => hTape,⟨out,rfl,hOut,cOut⟩,hPad,
    cTree,cRoot,fun _ => cTape,room.tree,room.mask,room.table⟩⟩

end Concrete
end CompactFE
