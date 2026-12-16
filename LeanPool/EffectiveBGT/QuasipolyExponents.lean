/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

/-! The degrees in the fourth-power quasipolynomial structure and growth estimates. -/

@[expose] public section
namespace BGT

/-- Degree in the rank, step, and normal-form constant bounds for the basic structure theorem. -/
def quasipolyStructureExponent : Nat := 11560000

/-- Degree in the density and covering losses for the basic structure theorem. -/
def quasipolyLossExponent : Nat := 2 * quasipolyStructureExponent

/-- Degree in the density and covering losses after enforcing a logarithmic step bound. -/
def quasipolyLogStepLossExponent : Nat := 1 + quasipolyStructureExponent * 6

/-- Degree in the main projected-root contribution to the extraction cost. -/
def projectedRootBudgetExponent : Nat := 7006 * 1650

/-- Degree in the total projected-root cost for testing a logarithmic number of digits. -/
def projectedRootDigitExponent : Nat := projectedRootBudgetExponent + 2

end BGT
