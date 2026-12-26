module
public import FE.Printing
public import Shared.Complexity.PolyTime.Machine.Circuit
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Simulate the uniform obfuscator on each fixed tuple of parameters.
The common string and coins are input wires in the resulting circuits. -/
noncomputable section
namespace CompactFE.Dynamic
open Complexity Cryptography ThreeXors.Paper
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 3200000
variable {κ c₀ a₀ z : ℕ} {O : Obf κ c₀ a₀}

def work (P : ObfuscatorParameters κ c₀) (a₀ : ℕ) :=
  2*(P.W + P.j + P.m + P.l + P.t + P.length a₀)+12

theorem circuits_of_provider (h : ObfuscationWorks κ c₀ a₀ z O) :
    ∃ c : ℕ, ∀ P : ObfuscatorParameters κ c₀,
      HasCirc (Function.uncurry fun w => (O P w).obf) (work P a₀ ^ c) ∧
      HasCirc (Function.uncurry fun w => (O P w).eval) (work P a₀ ^ c) := by
  let A := ObfuscatorParameters κ c₀
  let e (p : A) := Complexity.Tree.node (enc p) (enc (p.length a₀))
  have hl : PTime e (fun p => p.l) := PTree.self.fst.snd.snd.snd.fst
  have ht : PTime e (fun p => p.t) := PTree.self.fst.snd.snd.snd.snd
  have hr : PTime e (fun p => p.length a₀) := PTree.self.snd
  have bd (p : A) : (e p).size + 1 = work p a₀ := by
    change (Complexity.Tree.node (Complexity.Tree.node (enc p.W) (.node (enc p.j) (.node (enc p.m)
      (.node (enc p.l) (enc p.t))))) (enc (p.length a₀))).size + 1 = _
    simp only [Complexity.Tree.size, size_enc_nat, work]; omega
  have R := PSpace.cube hr
  have E := R.prod (R.prod (PSpace.cube hl))
  have C : PSpace e (fun p => Description p.l p.t p.t) :=
    .arrow (.fin ((hl.addNat ht).addNat ht)) (.arrow (.fin ((hl.addNat ht).addNat ht))
      (.const (F2 → F2 → F2)))
  have B := R.prod (C.prod R)
  obtain ⟨s,⟨d,hd⟩,ob⟩ := PTime.hasCirc (f := fun p => Function.uncurry fun w => (O p w).obf)
    (h.efficient.1.ptime.pull (fun p => p) (PTree.self.fst.fst.node PTree.self.snd)) B R
  obtain ⟨s',⟨d',hd'⟩,ev⟩ := PTime.hasCirc (f := fun p => Function.uncurry fun w => (O p w).eval)
    (h.efficient.2.ptime.pull (fun p => p) (PTree.self.fst.fst.node PTree.self.snd)) E (PSpace.cube ht)
  refine ⟨d+d', fun p => ⟨(ob p).mono ?_,(ev p).mono ?_⟩⟩
  · rw [← bd]; exact (hd p).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · rw [← bd]; exact (hd' p).trans (Nat.pow_le_pow_right (by omega) (by omega))
end CompactFE.Dynamic
