module
public import FE.StateWires
public import FE.DynamicSecurity
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The stream underlying every request is fixed before the observer,
the number of keys and all circuit size limits are quantified. -/
noncomputable section
namespace CompactFE.Dynamic
open Complexity Cryptography AnyInput Stretch
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 2600000
variable {d t n l S B H c r Q N : ℕ} {ε γ : ℝ} {Y : Type}

structure Draw (d : ℕ) where
  sampler : Str (coins d) → Reply d
  fits : 2*shortSeed d ≤ samples d*ell d
  bits : 0 < shortSeed d

namespace Draw
variable (D : Draw d)
def tag := generator D.fits D.sampler
def step (z : State d) :=
  rearrange (halves (shortSeed d)) (z.1,D.tag z.1 z.2)

theorem block (hd : 0 < d) (hard : (experiment d hd).DecisionHard H ε)
    (close : Close (samplingLoss d) (law D.sampler) ((errors d hd).iid (Fin (samples d))))
    (cost : HasCirc (fun z : State d => raw D.sampler z.1 z.2) c) :
    Pseudorandom (law D.step) H (samplingLoss d + ε) ∧ HasCirc D.step c := by
  let split := (halves (shortSeed d))
  obtain ⟨hw,hu⟩ := halves_spec (shortSeed d)
  have w : IsProj (rearrange (M := PublicMatrix d) split) :=
    (hw.comp IsProj.id.snd).fst.prodMk (IsProj.id.fst.prodMk (hw.comp IsProj.id.snd).snd)
  refine ⟨?_,w.comp_circ (((IsProj.id.fst.hasCirc (s := 0)).prodMk
    ((wire_bits D.fits).comp_circ cost)).mono (by omega))⟩
  have h := (specified_generator hd hard D.fits D.sampler close).map_proj w
  rw [unif_prod_unif] at h
  unfold Pseudorandom step tag
  rw [law_prod, ← rearrange_uniform (M := PublicMatrix d) hu]
  exact h

variable (Y : Type) [Bits Y] [AddCommGroup Y] [LinearBits Y] [Finite Y]

theorem enough (pos : 0 < shortSeed d) :
    len Y ≤ len (Fin (len Y) → Str (shortSeed d)) := by
  simp only [Str,len_fun,Fintype.card_fin,len_F2,mul_one]
  exact Nat.le_mul_of_pos_right _ pos

variable [Coded (Idx Y)]

def produce (r : Str (longSeed d)) : Y :=
  let p := selectBits Y D.bits
  p (stream D.step (len Y) (start d r))

theorem produce_secure (hg : Pseudorandom (law D.step) H ε) (hc : HasCirc D.step c)
    (room : B + r*c ≤ H) (h : len Y ≤ r) :
    Pseudorandom (law (D.produce Y)) B (r*ε) ∧ HasCirc (D.produce Y) (r*c) := by
  have he := (start_proj d)
  let p := selectBits Y D.bits
  have hp := select_proj Y D.bits
  have u := select_uniform Y D.bits
  have hmul := Nat.mul_le_mul_right c h
  obtain ⟨sec,cost⟩ := expand hg hc ((Nat.add_le_add_left hmul B).trans room) p hp u
  refine ⟨?_,(cost.comp_proj he).mono hmul⟩
  unfold produce
  rw [law_comp (start_uniform d) (fun w => p (stream D.step (len Y) w))]
  exact Indist.mono sec le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Indist.nonneg hg))

end Draw

variable (T : Draw t) (D : Draw d)
def make (n l : ℕ) : Core n (shortSeed t) (2*shortSeed t) (longSeed d) l (PublicMatrix t) where
  maps := unif _
  tag := T.tag
  G := D.produce _
  R := D.produce _
  out := D.produce _
  tape _ := D.produce _
  pad _ := D.produce _

structure Budget (n l t d Q S N B c r H : ℕ) : Prop where
  tree : S + 1*(r*c) + (1*(2*shortSeed t)+1)*((2*shortSeed t)*(r*c)) ≤ B
  mask : S + Q*(r*c) + Q*(l*(r*c)) ≤ B
  table : S + (2*S+1)*2 ≤ B
  generation : B + r*c ≤ H
  grow : len (Str (longSeed d) × Str (longSeed d)) ≤ r
  bundle : len (Bundle n (longSeed d)) ≤ r
  final : len (Lbl (longSeed d)) ≤ r
  tape : ∀ f : Query n, querySize f ≤ N → len (TapeFor f (longSeed d)) ≤ r
  pad : ∀ f : Query n, querySize f ≤ N →
    len (Pke.Garble.Pads (longSeed d) (GC.Nodes (n+2) f.1 f.2.1)) ≤ r

theorem supply (ht : 0 < t) (hd : 0 < d)
    (short : (experiment t ht).DecisionHard S γ) (long : (experiment d hd).DecisionHard H ε)
    (ft : Close (samplingLoss t) (law T.sampler) ((errors t ht).iid (Fin (samples t))))
    (fd : Close (samplingLoss d) (law D.sampler) ((errors d hd).iid (Fin (samples d))))
    (cost : HasCirc (fun z : State d => raw D.sampler z.1 z.2) c)
    (room : Budget n l t d Q S N B c r H) :
    (make T D n l).Supplies Q S N B (r*c) (samplingLoss t + γ) (r*(samplingLoss d + ε)) := by
  obtain ⟨hg,hc⟩ := D.block hd long fd cost
  have tree := D.produce_secure _ hg hc room.generation room.grow
  have bundle := D.produce_secure _ hg hc room.generation room.bundle
  have final := D.produce_secure _ hg hc room.generation room.final
  exact ⟨specified_generator ht short T.fits T.sampler ft,tree.1,bundle.1,final.1,
    tree.2,bundle.2,final.2,
    fun f h => (D.produce_secure _ hg hc room.generation (room.tape f h)).1,
    fun f h => (D.produce_secure _ hg hc room.generation (room.tape f h)).2,
    fun f h => (D.produce_secure _ hg hc room.generation (room.pad f h)).1,
    room.tree,room.mask,room.table⟩

end CompactFE.Dynamic
