module
public import FE.EncWiring
@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-! Uniformity of the encryption algorithm, given the evaluator of the
published short program. Matrix and row expansion use the actual samplers. -/
noncomputable section
namespace CompactFE.Dynamic.Construction
open Target Complexity Cryptography
set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1500000
variable {κ c₀ a₀ u : ℕ} {sel : Bool}
variable (D : Construction κ c₀ u sel) (O : Obf κ c₀ a₀)

theorem encrypt_uniform (h : D.Samplers) (ev : Efficient (D.Evaluation O)) :
    Efficient (D.family O).encrypt :=
  Machine.encryption (u := u) (sel := sel) (w := (D.family O).width)
    D.short D.long (D.Evaluation O) h.short h.long ev

end CompactFE.Dynamic.Construction
