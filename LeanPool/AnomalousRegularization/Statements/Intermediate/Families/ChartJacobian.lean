/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousRegularization.Sobolev.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! The Jacobian of a chart transition. -/

@[expose] public noncomputable section

open Homogenization AVRegularity.Sobolev

namespace AVRegularity

/-- The Jacobian `J_{ia}(y') = ∂_a Υ_i(y')`. -/
def chartJacobian (Υ : Vec 2 → Vec 2) (y : Vec 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i a => fderiv ℝ Υ y (basisVec a) i

end AVRegularity
