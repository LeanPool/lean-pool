/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Geometry.InvariantTheory.TensorInvariants
public import LeanPool.ABCConjecture.NumberTheory.Vojta.Geometry.Slope.TangentTensorCriterion
import LeanPool.ABCConjecture.NumberTheory.Vojta.Geometry.Slope.TensorReduction
import LeanPool.ABCConjecture.NumberTheory.Vojta.Geometry.Slope.TensorSlopeBound
import LeanPool.ABCConjecture.NumberTheory.Vojta.Geometry.Slope.TangentSlopeBound

/-!
Tensor bound from invariant theory and dlog isometry.
-/

namespace OAI.NumberTheory.Vojta.Geometry

public theorem tensorBound (git : InvariantTheory.TensorPrinciple)
    (iso : DlogIsometry) : TensorBound :=
  tensorReduction (slopeInequality git) (tangentBound_of_transfer iso)

end OAI.NumberTheory.Vojta.Geometry
