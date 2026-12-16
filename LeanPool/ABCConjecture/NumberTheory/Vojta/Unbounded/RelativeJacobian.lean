/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Transfer.JacobianInequalities
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.LinearForms.Bounds
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Switch.RationalJacobianBound
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Transfer.RelativeBound

/-! # Relative Jacobian -/

namespace OAI.NumberTheory.Vojta.Unbounded

/-- The relative Jacobian inequality. -/
public theorem relativeJacobianBound : RelativeJacobianBound :=
  relativeJacobianBound_of_rationalJacobian
    (rationalJacobianBound_of_jointRadical LinearForms.jointRadicalBound)

end OAI.NumberTheory.Vojta.Unbounded
