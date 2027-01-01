/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module
public meta import Lean
public import LeanPool.ErdosNesetril.Replay.ReplayLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualAssembly

/-! Materialize the exact terms of a closed certificate row for the sorting check. -/

open Lean Elab Term
open EN.Certificate

namespace ReplayMaterialization

public meta section

private def weakHead (expression : Expr) : TermElabM Expr := do
  match Kernel.whnf (← getEnv) {} expression with
  | .ok reduced => pure reduced
  | .error _ => throwError "kernel normalization failed"

private def readNatural (expression : Expr) : TermElabM Nat := do
  let value ← weakHead expression
  match value.rawNatLit?.or value.nat? with
  | some n => pure n
  | none => throwError "expected natural numeral, got {value.getAppFn}"

private def readInteger (expression : Expr) : TermElabM Int := do
  let value ← weakHead expression
  if value.isAppOf ``Int.ofNat then
    return Int.ofNat (← readNatural value.getAppArgs[0]!)
  if value.isAppOf ``Int.negSucc then
    return Int.negSucc (← readNatural value.getAppArgs[0]!)
  throwError "expected integer numeral, got {value.getAppFn}"

private def readList (expression : Expr) : TermElabM (Array Expr) := do
  let mut remaining := expression
  let mut result := #[]
  repeat
    let reduced ← weakHead remaining
    if reduced.isAppOf ``List.nil then
      return result
    unless reduced.isAppOf ``List.cons do
      throwError "expected List constructor, got {reduced.getAppFn}"
    let args := reduced.getAppArgs
    result := result.push args[1]!
    remaining := args[2]!
  return result

private def encodeRow (expression : Expr) : TermElabM String := do
  let pair ← weakHead expression
  unless pair.isAppOf ``Prod.mk do
    throwError "expected coefficient pair"
  let args := pair.getAppArgs
  let key ← weakHead args[2]!
  let rat ← weakHead args[3]!
  unless key.isAppOf ``PatternKey.mk && rat.isAppOf ``Rat.mk' do
    throwError "expected certificate key and rational, got {key.getAppFn} and {rat.getAppFn}"
  let fields := key.getAppArgs
  let numerics ← fields.toList.take 4 |>.mapM readNatural
  let leaves ← weakHead fields[4]!
  unless leaves.isAppOf ``Array.mk do
    throwError "expected leaves array"
  let list ← readList leaves.getAppArgs[1]!
  let leafCounts ← list.toList.mapM readNatural
  let rational := rat.getAppArgs
  let numerator ← readInteger rational[0]!
  let denominator ← readNatural rational[1]!
  return String.intercalate " " ([toString numerator, toString denominator] ++
    (numerics ++ leafCounts).map toString)

/-- Normalize a closed list of key-coefficient pairs into the existing literal representation. -/
elab "materializedPatternRows% " input:term : term => do
  let expression ← elabTermEnsuringType input (mkConst ``ReplayTerms)
  synthesizeSyntheticMVarsNoPostponing
  let expression ← instantiateMVars expression
  if expression.hasFVar || expression.hasMVar then
    throwError "expected a closed coefficient list"
  let entries ← readList expression
  let encoded ← entries.toList.mapM encodeRow
  let literal := Syntax.mkStrLit (String.intercalate ";" encoded)
  elabTermEnsuringType (← `(term| patternRows% $literal)) (mkConst ``ReplayTerms)

end

end ReplayMaterialization
