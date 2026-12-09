/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public meta import Lean.Elab.Command

/-! # Challenge proof holes -/

public meta section

open Lean Elab Command

/-- Give both variants module-qualified names. Suppress only the proof-hole
warning, exclusively in a top-level Challenge. -/
elab "challenge_pair" : command => do
  let moduleName ← getMainModule
  match moduleName.components with
  | [`LeanPool, _, `Challenge] =>
    modifyScope fun scope =>
      { scope with currNamespace := moduleName, opts := scope.opts.setBool `warn.sorry false }
  | [`LeanPool, _, `Submission] =>
    modifyScope fun scope => { scope with currNamespace := moduleName }
  | _ => throwError "challenge_pair is reserved for top-level Challenge and Submission modules"
