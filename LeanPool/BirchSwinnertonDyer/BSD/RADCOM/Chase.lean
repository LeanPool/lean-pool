/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public meta import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Chase.Solver
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Elab.ConfigEval

/-! Implementation of `chase`; not a user-facing import. -/

public meta section
namespace OAI.NumberTheory.BSD.RADCOM.Chase
open Lean Meta Elab Tactic

/-- Declares `elabConfig` to elaborate tactic options into a `Config` value. -/
declare_config_elab elabConfig Config

/-- Builds a proof of `p` by the chase, using the supplied facts and, unless `only`, the local
context. -/
def proveGoal (norm : NormBatch) (p : Expr) (cfg : Config) (only : Bool)
    (facts : Array Expr) : MetaM Expr := do
  withNewMCtxDepth <| withConfig (fun _ => { transparency := .instances }) do
    let p ← instantiateMVars p
    let mut premises := #[]
    for h in facts do
      let h ← instantiateMVars h
      premises := premises.push ⟨← instantiateMVars (← inferType h), h⟩
    unless only do
      for decl in ← getLCtx do
        if !decl.isImplementationDetail then
          premises := premises.push ⟨← instantiateMVars decl.type, decl.toExpr⟩
    let proof ← instantiateMVars (← Solver.run norm p premises cfg)
    if ← hasAssignableMVar proof then throwError "chase: internal unresolved metavariable"
    -- Final conversion; the kernel will check the full proof.
    unless ← withTransparency .all <| Triggers.same (← inferType proof) p do
      throwError "chase: result type mismatch"
    return proof

/-- Closes the main goal with the chase, after elaborating the configuration and the extra facts. -/
def close (norm : NormBatch) (cfg : Syntax) (only : Bool) (args : Array Term) : TacticM Unit := do
  let goal ← getMainGoal
  closeMainGoalUsing `chase fun p _ => do
    let start := (← getMCtx).mvarCounter
    let cfg ← elabConfig cfg
    let facts ← args.mapM fun arg => elabTerm arg none
    for f in facts do
      logUnassignedAndAbort (← filterOldMVars (← getMVars f) start)
    if ← goal.isAssignedOrDelayedAssigned then throwError "chase: goal already assigned"
    proveGoal norm p cfg only facts

end OAI.NumberTheory.BSD.RADCOM.Chase
