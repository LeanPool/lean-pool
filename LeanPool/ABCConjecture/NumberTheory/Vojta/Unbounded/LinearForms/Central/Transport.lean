/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.LinearForms.Central.CentralShift
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.LinearForms.Central.Construction
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.HermiteBounds

/-! # Transport for Central -/

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

public theorem shiftBound : ShiftBound :=
  of_hermite AlgebraicTransport.Hermite.interpolationBound

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
