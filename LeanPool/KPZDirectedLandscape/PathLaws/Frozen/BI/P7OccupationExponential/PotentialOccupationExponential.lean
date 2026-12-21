/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P7OccupationExponential.PotentialOccupation
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-! # Potential occupation exponential -/

@[expose] public section

open Set

open scoped NNReal ENNReal

namespace PathLaws

/-- The exponential of the potential occupation multiplied by `α`. -/
noncomputable def potentialOccupationExponential {E : Type*} {T : ℝ≥0}
    (α : ℝ≥0) (V : E → ℝ≥0) (X : Iic T → E) : ℝ≥0∞ :=
  EReal.exp (((α : ℝ≥0∞) * potentialOccupation V X).toEReal)

end PathLaws

end
