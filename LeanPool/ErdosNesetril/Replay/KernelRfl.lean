/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public meta import Lean

/-! Certify closed equalities by kernel reduction and fall back to a supplied proof. -/
open Lean Elab Tactic Meta
public meta section
private def proveClosedReflexivity (checkBeforeAdding : Bool) : TacticM Unit :=
  withMainContext do
    let goal ← getMainGoal
    let type ← instantiateMVars (← goal.getType)
    let some (_, lhs, rhs) := type.eq? | throwError "expected an equality"
    if type.hasFVar || type.hasMVar || type.hasLevelParam then
      throwError "expected a closed equality"
    -- Only the tactic with a fallback needs to detect failed conversion before
    -- the asynchronous kernel check of the auxiliary theorem.
    if checkBeforeAdding && !Kernel.isDefEqGuarded (← getEnv) (← getLCtx) lhs rhs then
      throwError "the sides are not definitionally equal"
    let proof ← mkEqRefl rhs
    let lemmaName ← mkAuxLemma [] type proof
    goal.assign (mkConst lemmaName)
    replaceMainGoal []

/-- For closed, monomorphic equalities, let the kernel check a reflexivity proof. -/
elab (name := checkedRflSyntax) "checked_rfl" : tactic => proveClosedReflexivity false

/-- Try kernel reflexivity on a closed equality. For other decidable goals,
fall back to kernel decision. -/
elab (name := checkedEqSyntax) "checked_eq" : tactic => do
  let before ← saveState
  try
    proveClosedReflexivity true
  catch _ =>
    before.restore
    evalTactic (← `(tactic| decide +kernel))

end
