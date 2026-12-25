module
public import Lean.LabelAttribute
public meta import Lean.LabelAttribute
@[expose] public meta section


/-! The attribute by which the rules of the tactic ptime are tagged. -/

/-- Marks a rule for the tactic ptime. -/
register_label_attr ptime
