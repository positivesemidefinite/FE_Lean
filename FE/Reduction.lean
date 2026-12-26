module
public import FE.Compile
public import FE.Finite
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! A joint finite reduction. The obfuscator and its security hypothesis
are explicit. The conclusion concerns one size of gate and output tables. -/
noncomputable section
namespace CompactFE.Concrete
open Complexity Cryptography Programs Small ThreeXors.Paper
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3300000
variable {n o s l t d Q c r B : ℕ} {ρ γ ζ : ℝ} {κ c₀ a₀ z β : ℕ}
variable {O : ∀ p : ObfuscatorParameters κ c₀,
  Str (p.length a₀) → DescriptionObfuscator p.l p.t (p.length a₀) (p.length a₀)}

structure ProgramSizes (D : Instance n o s l t d Unit Unit)
    (p : ObfuscatorParameters κ c₀) : Prop where
  positive : 0 < p.l
  sendInputs : len (Str (shortSeed t)) ≤ p.l
  readInputs : len (Str (2*shortSeed t)) ≤ p.l
  sendOutputs : len (Rows n (longSeed d)) ≤ p.t
  readOutputs : len (Literal n (longSeed d) (Table n (longSeed d) o s)) ≤ p.t
  sender : ∀ i, HasCirc (send D i) p.t
  reader : ∀ i, HasCirc (Small.read D i) p.t

def build (D : Instance n o s l t d Unit Unit) (p : ObfuscatorParameters κ c₀)
    (O : ∀ q : ObfuscatorParameters κ c₀,
      Str (q.length a₀) → DescriptionObfuscator q.l q.t (q.length a₀) (q.length a₀))
    (bounds : ProgramSizes D p) :=
  install p D O
    (Small.compile bounds.positive bounds.sendInputs bounds.sendOutputs bounds.sender)
    (Small.compile bounds.positive bounds.readInputs bounds.readOutputs bounds.reader)

def Guarantee {p : ObfuscatorParameters κ c₀} (E : Instance n o s l t d (Package p a₀) (Package p a₀))
    (Q β : ℕ) (γ ζ : ℝ) : Prop :=
  let η := 1/(2:ℝ)^2^p.m
  let ε := 2^p.l/(2:ℝ)^β + η
  let A₀ := loss (shortSeed t) (2*shortSeed t) Q η ε γ (missingLoss (2*shortSeed t) ζ)
  let B₀ := n*maskingLoss Q l ζ + Q*tableLoss n o s ζ
  E.eval = (fun f => f.run) ∧
  (∀ R : PublicMatrix t × Package p a₀ →
      Ingredients.Requests (Circuit n o s) (Issued l (Circuit n o s) (Package p a₀)) Q,
    (E.scheme.setup.ex fun w => E.scheme.failure w.1 w.2 (R w.1)) ≤ (Q+1:ℝ)*η) ∧
  (∀ A : Observer (PublicMatrix t) (Package p a₀) n (2*shortSeed t) (longSeed d) l
      (Circuit n o s) (Package p a₀), ObserverCost E A Q (2^β) →
    let adv := |accept E.eval A false E.scheme.real - accept E.eval A true E.scheme.real|
    adv ≤ 2*A₀ + 2^(2*n+1)*B₀ + (Q.choose 2:ℝ)/2^l ∧
    (∀ v, (∀ pk, Announces v (A pk)) → adv ≤ 2*A₀ + 2*B₀ + (Q.choose 2:ℝ)/2^l))

theorem guarantee (D : Instance n o s l t d Unit Unit) (pad : Pad n (longSeed d) o s)
    (hn : 2 ≤ n) (layout : Layout D hn pad) (gen : Generators D pad (2^β) B c Q γ ζ)
    (p : ObfuscatorParameters κ c₀) (bounds : ProgramSizes D p)
    (obf : ObfuscationWorks κ c₀ a₀ z O) (hyp : p.HypothesisFor z p.m β) :
    Guarantee (p := p) (a₀ := a₀) (build D p O bounds) Q β γ ζ := by
  let Cs := Small.compile bounds.positive bounds.sendInputs bounds.sendOutputs bounds.sender
  let Cr := Small.compile bounds.positive bounds.readInputs bounds.readOutputs bounds.reader
  let E := install p D O Cs Cr
  have lay : Layout E hn pad := ⟨layout.eval,layout.encode,layout.decode⟩
  have g : Generators E pad (2^β) B c Q γ ζ :=
    ⟨gen.tag,gen.tree,gen.root,gen.tape,gen.masks,gen.rows,gen.treeCost,
      gen.rootCost,gen.tapeCost,gen.room,gen.maskRoom,gen.gcRoom⟩
  have h := obfuscations p D Cs Cr obf hyp
  obtain ⟨good,adv⟩ := compiled D pad hn layout gen p Cs Cr obf hyp
  refine ⟨lay.eval,good,fun A hc => ⟨adv A hc,fun v sel => ?_⟩⟩
  have hz := Indist.nonneg gen.tree
  exact E.finite_selective A v sel (program_security E pad h g) hc.first
    (private_inputs E A hn pad lay g hc) (by positivity) (by unfold missingLoss; positivity)
    (by unfold maskingLoss; positivity) (by unfold tableLoss; positivity)


/-- Both challenges and simultaneous correctness for one fixed pair of
gate and output sizes, with the same algorithms and the same bounds on
all other resources. The observer tests and the short-input obfuscation
hypothesis still have to be justified to instantiate this result. -/
theorem finite_reduction (lwe : Assumption21 ρ) :
    ∃ i₀ : ℕ, ∀ i j : ℕ, i₀ ≤ i → i₀ ≤ j →
      let t := 4^i
      let d := 4^j
      ∀ n o s l Q c r B β : ℕ, ∀ hn : 2 ≤ n, 2^β ≤ hardness ρ t →
      ∀ f : Str (coins t) → Reply t,
        Close (samplingLoss t) (law f) ((errors t (by unfold t; positivity)).iid (Fin (samples t))) →
      ∀ sample : Str (coins d) → Reply d,
        Close (samplingLoss d) (law sample) ((errors d (by unfold d; positivity)).iid (Fin (samples d))) →
        HasCirc (fun z : Stretch.State d => raw sample z.1 z.2) c →
        Room n o s l Q (2^β) B c r (hardness ρ d) t d →
        ∃ (D : Instance n o s l t d Unit Unit) (pad : Pad n (longSeed d) o s),
          D.maps = unif _ ∧ (∃ h, D.tag = generator h f) ∧ Layout D hn pad ∧
          ∀ {κ c₀ a₀ z : ℕ} (p : ObfuscatorParameters κ c₀)
            (O : ∀ q : ObfuscatorParameters κ c₀,
              Str (q.length a₀) → DescriptionObfuscator q.l q.t (q.length a₀) (q.length a₀))
            (bounds : ProgramSizes D p), ObfuscationWorks κ c₀ a₀ z O →
            p.HypothesisFor z p.m β →
            Guarantee (p := p) (a₀ := a₀) (build D p O bounds) Q β
              (samplingLoss t + error ρ t) (r*(samplingLoss d + error ρ d)) := by
  obtain ⟨i₀,h⟩ := two_dimensions lwe
  refine ⟨i₀,?_⟩
  intro i j hi hj t d n o s l Q c r B β hn hs f hf sample hsample cost room
  obtain ⟨D,pad,hm,ht,lay,gen⟩ := h i j hi hj n o s l Q c r B (2^β) hn hs f hf sample hsample cost room
  exact ⟨D,pad,hm,ht,lay,fun p _ bounds obf hyp => guarantee D pad hn lay gen p bounds obf hyp⟩

end CompactFE.Concrete
