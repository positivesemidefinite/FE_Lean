module
public import FE.Base
@[expose] public section


/-! # Teaching `positivity` a lemma

After the command `positivity_lemma f_nonneg`, where `f_nonneg` concludes `0 ≤ f …` or `0 < f …`, the tactic `positivity`
applies that lemma to terms of the form `f …`. -/

namespace Shared

open Lean Meta Elab Command Mathlib.Meta.Positivity

/-- The extension of `positivity` that applies one lemma, and proves its hypotheses by `assumption` or `positivity`. -/
meta def positivityByLemma (name : Name) : PositivityExt where
  eval {_ _} _ p e := match p with
  | none => failure
  | some _ => do
    let lem ← mkConstWithFreshMVarLevels name
    let (args, binders, conclusion) ← forallMetaTelescope (← inferType lem)
    guard (← withReducibleAndInstances (isDefEq conclusion.appArg! e))
    for arg in args, binder in binders do
      let goal := arg.mvarId!
      unless ← goal.isAssigned do
        if binder.isInstImplicit then goal.inferInstance else goal.assumption <|> positivity goal
    let proof ← instantiateMVars (mkAppN lem args)
    return if conclusion.isAppOf ``LT.lt then .positive proof else .nonnegative proof

/-- Lets `positivity` use these lemmas, each of which concludes `0 ≤ f …` or `0 < f …`. -/
elab "positivity_lemma " lemmas:(colGt ident)+ : command => do
  for lem in lemmas do
    let name ← liftCoreM (realizeGlobalConstNoOverloadWithInfo lem)
    let term := (← getConstInfo name).type.getForallBody.appArg!
    let holes : Array Term := Array.replicate term.getAppNumArgs (← `(_))
    let pattern ← `(@$(mkCIdent term.getAppFn.constName!) $holes*)
    elabCommand (← `(@[positivity $pattern:term] meta def $(mkIdent (`_root_ ++ name ++ `extension)) : PositivityExt :=
      positivityByLemma $(quote name)))

end Shared
