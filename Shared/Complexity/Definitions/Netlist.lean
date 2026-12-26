module
public import FE.Statement
public import Shared.Complexity.Definitions.Bits
public import Shared.Complexity.Definitions.Encoding
@[expose] public section


/-!
# Circuits as data

The description of a circuit whose gates have two arguments, for problems and algorithms that take circuits as inputs or
produce them.
-/

noncomputable section

namespace Complexity


namespace Gates
variable {ι κ : Type} {s : ℕ} (C : Gates ι κ s) (x : ι → F2)




end Gates



end Complexity
