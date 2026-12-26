module
public import FE.Publish
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! The finite reduction, isolating the remaining hypotheses. Both scales
are obtained from Assumption 2.1 at exactly the same exponent. This
result does not assert existence of the short-input compiler. -/
noncomputable section
namespace CompactFE.Concrete
open Cryptography Complexity Filter Programs Small ThreeXors.Paper
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2400000
variable {n o s l t d Q c r B S : ℕ} {ρ : ℝ} {γ ζ : ℝ}

def bare (n o s l t d : ℕ) : Instance n o s l t d Unit Unit where
  eval := fun f => f.run
  maps := unif _
  tag := fun _ _ => 0
  G := fun _ => 0
  R := fun _ => 0
  E := fun _ _ => 0
  P := 0
  garble := fun _ _ => 0
  decode := fun _ _ _ => 0
  fullPublic := fun _ _ => .pure ()
  secret := fun _ _ _ _ => .pure ()
  sendEval := fun _ _ => 0
  readEval := fun _ _ _ => 0
  puncturePublic := fun _ _ => .pure ()
  punctureSecret := fun _ _ _ _ _ => .pure ()

def hardness (ρ : ℝ) (d : ℕ) : ℕ := 2^level ρ d
def error (ρ : ℝ) (d : ℕ) : ℝ := 1/(2:ℝ)^level ρ d

/-- At every sufficiently large pair of powers of four, the two uses
of the LWE hypothesis have the joint quantifier order required by FE. -/
theorem two_dimensions (lwe : Assumption21 ρ) :
    ∃ i₀ : ℕ, ∀ i j : ℕ, i₀ ≤ i → i₀ ≤ j →
      let t := 4^i
      let d := 4^j
      ∀ n o s l Q c r B S : ℕ, ∀ hn : 2 ≤ n, S ≤ hardness ρ t →
      ∀ f : Str (coins t) → Reply t,
        Close (samplingLoss t) (law f) ((errors t (by unfold t; positivity)).iid (Fin (samples t))) →
      ∀ sample : Str (coins d) → Reply d,
        Close (samplingLoss d) (law sample) ((errors d (by unfold d; positivity)).iid (Fin (samples d))) →
        HasCirc (fun z : Stretch.State d => raw sample z.1 z.2) c →
        Room n o s l Q S B c r (hardness ρ d) t d →
        ∃ (D : Instance n o s l t d Unit Unit) (pad : Pad n (longSeed d) o s),
          D.maps = unif _ ∧ (∃ h, D.tag = generator h f) ∧ Layout D hn pad ∧ Generators D pad S B (r*c) Q
            (samplingLoss t + error ρ t) (r*(samplingLoss d + error ρ d)) := by
  obtain ⟨i₀,h⟩ := eventually_atTop.1 (lwe.and (eventually_ge_atTop 1))
  refine ⟨i₀,?_⟩
  intro i j hi hj t d n o s l Q c r B S hn hs f hf sample hsample cost room
  obtain ⟨hi',pi⟩ := h i hi
  obtain ⟨hj',pj⟩ := h j hj
  obtain ⟨D,pad,hm,ht,lay,gen⟩ := supplies hn (by positivity) (by positivity)
    (Indist.mono hi' hs le_rfl) hj' (fits i pi) (fits j pj) f hf sample hsample cost room
    (bare n o s l t d)
  exact ⟨D,pad,hm,⟨_,ht⟩,lay,gen⟩

variable {κ c₀ a₀ z β : ℕ}
variable {O : ∀ p : ObfuscatorParameters κ c₀,
  Str (p.length a₀) → DescriptionObfuscator p.l p.t (p.length a₀) (p.length a₀)}

/-- Compiling both public topologies preserves all previously established
generator and garbling properties. -/
theorem compiled (D : Instance n o s l t d Unit Unit) (pad : Pad n (longSeed d) o s)
    (hn : 2 ≤ n) (layout : Layout D hn pad) (gen : Generators D pad (2^β) B c Q γ ζ)
    (p : ObfuscatorParameters κ c₀) (Cs : Compiler p.l p.t (send D))
    (Cr : Compiler p.l p.t (Small.read D)) (obf : ObfuscationWorks κ c₀ a₀ z O)
    (hyp : p.HypothesisFor z p.m β) :
    let E := install p D O Cs Cr
    let η := 1/(2:ℝ)^2^p.m
    let ε := 2^p.l/(2:ℝ)^β + η
    (∀ R : PublicMatrix t × Package p a₀ →
        Ingredients.Requests (Circuit n o s) (Issued l (Circuit n o s) (Package p a₀)) Q,
      (E.scheme.setup.ex fun w => E.scheme.failure w.1 w.2 (R w.1)) ≤ (Q+1:ℝ)*η) ∧
    (∀ A : Observer (PublicMatrix t) (Package p a₀) n (2*shortSeed t) (longSeed d) l
        (Circuit n o s) (Package p a₀), ObserverCost E A Q (2^β) →
      |accept E.eval A false E.scheme.real - accept E.eval A true E.scheme.real| ≤
        2*loss (shortSeed t) (2*shortSeed t) Q η ε γ (missingLoss (2*shortSeed t) ζ) +
        2^(2*n+1)*(n*maskingLoss Q l ζ + Q*tableLoss n o s ζ) + (Q.choose 2:ℝ)/2^l) := by
  intro E η ε
  have lay : Layout E hn pad := ⟨layout.eval,layout.encode,layout.decode⟩
  have g : Generators E pad (2^β) B c Q γ ζ :=
    ⟨gen.tag,gen.tree,gen.root,gen.tape,gen.masks,gen.rows,gen.treeCost,
      gen.rootCost,gen.tapeCost,gen.room,gen.maskRoom,gen.gcRoom⟩
  have h := obfuscations p D Cs Cr obf hyp
  exact ⟨fun R => simultaneous E hn pad lay h (by positivity) R,
    fun A hc => Concrete.adaptive E A hn pad lay h g hc (by positivity)⟩

end CompactFE.Concrete
