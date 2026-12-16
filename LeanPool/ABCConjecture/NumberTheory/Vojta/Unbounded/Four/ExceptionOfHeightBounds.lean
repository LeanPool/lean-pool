/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.Minimality
public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.HigherAbc.DegreeEstimate
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.HigherAbc.ThreeTerms
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.CurveHeight.HeightMachine
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.LowGenus.GenusTest
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.Necessity.ForcedCurves
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.Sufficiency.CurveEstimate

/-! # Four-term exception from the linear forms bound -/

namespace OAI.NumberTheory.Vojta.Unbounded

open Four

public theorem minimalException_of_forms {d} (forms : LinearForms.UniformFormsBound d) :
    MinimalFourTermException ∧ DegreeBound (fun n => d 3 4 (HigherAbc.prec 3 n)) := by
  have := functionFieldTheory
  have := heightMachine
  have := LowGenus.classification
  have tr : Triple := triple (absoluteTriple_of_computableExceptionalDegree
    (computableExceptionalDegree_of_forms forms (n := 2) le_rfl))
  exact minimalException_of_curveBounds (suff tr) necessity
    (initial (computableExceptionalDegree_of_forms forms (by decide))) LowGenus.test_iff

end OAI.NumberTheory.Vojta.Unbounded
