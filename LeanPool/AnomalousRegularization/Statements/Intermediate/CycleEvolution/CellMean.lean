/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousRegularization.Sobolev
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The unit-cell average `P₀`. -/

@[expose] public noncomputable section

open MeasureTheory Homogenization

namespace AVRegularity

/-- `⟨u⟩ = ∫_{𝕋²} u`, the cell average of a complex cell function (`P₀ u` is the constant
`⟨u⟩`); `𝕋² = ℝ²/ℤ²` is realized by the open unit cube. For a non-integrable `u` the value is
the Bochner junk value `0`; every use in the statements is on an `L²` function. -/
def cellMean (u : Vec 2 → ℂ) : ℂ := ∫ x in AVenhance.unitCube, u x

end AVRegularity
