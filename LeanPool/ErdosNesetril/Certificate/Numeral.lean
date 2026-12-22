/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public meta import Lean

/-! Construct exact Lean numerals from digit strings in the certificate. -/

public meta section

/-- Reassemble a line-wrapped certificate literal as ordinary Lean numeral syntax. -/
macro "certificateNumeral% " digits:str : term => do
  let literal := Lean.Syntax.mkNumLit digits.getString
  unless literal.raw.isNatLit?.isSome do
    Lean.Macro.throwErrorAt digits "invalid certificate numeral"
  pure literal
