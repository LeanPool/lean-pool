/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.CurveHeight.HeightProperties
public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.CurveHeight.Positivity
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.CurveHeight.Radical
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.CurveHeight.Evaluation
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.FunctionField.DivisorTheory

/-!
# Curve height machine

The divisor height satisfies the curve height axioms.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Four

public instance heightMachine : HeightMachine where
  divHt_nonneg := CurveHeight.divHt_nonneg
  divHt_lineDiv := CurveHeight.divHt_lineDiv
  divHt_poles := CurveHeight.divHt_poles
  divHt_divs := CurveHeight.divHt_divs
  divHt_equiv := CurveHeight.divHt_equiv
  divHt_lower := CurveHeight.divHt_lower
  rad_compare := CurveHeight.rad_compare
  rad_compare_save := CurveHeight.rad_compare_save
  res_mem := CurveHeight.res_mem

end OAI.NumberTheory.Vojta.Unbounded.Four
