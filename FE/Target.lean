module
public import FE.Statement
public import FE.Asymptotic
@[expose] public section


/-! The unbounded circuit-family target. Its last declaration is a proposition,
not a proof. Uniform algorithms use the archive's explicit Turing machine
definition. A nonuniform observer is a deterministic transition circuit
with arbitrary advice, a state register and a polynomial clock. -/
noncomputable section
namespace CompactFE.Target
open Cryptography Complexity Filter
open scoped Classical





variable {u : ℚ} {sel : Bool} (D : Family u sel)






theorem request_unique {n : ℕ} (f g : Query n) {t : List Bool}
    (hf : encode f <+: t) (hg : encode g <+: t) : f = g := by
  obtain ⟨x,hx⟩ := hf
  obtain ⟨y,hy⟩ := hg
  exact enc_injective (Tree.word_append_inj (x := enc f) (y := enc g)
    (u := x) (v := y) (hx.trans hy.symm)).1





end CompactFE.Target
