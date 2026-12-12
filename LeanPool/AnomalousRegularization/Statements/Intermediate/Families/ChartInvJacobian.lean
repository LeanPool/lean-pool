/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousRegularization.Statements.Intermediate.Families.ChartJacobian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The inverse Jacobian of a chart transition. -/

@[expose] public noncomputable section

open Homogenization AVRegularity.Sobolev

namespace AVRegularity

/-- `K = J⁻¹` (the inverse Jacobian; an actual inverse when `det J = 1`). -/
def chartInvJacobian (Υ : Vec 2 → Vec 2) (y : Vec 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  (chartJacobian Υ y)⁻¹

end AVRegularity
