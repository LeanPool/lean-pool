/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.ExceptionOfHeightBounds
public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.LinearForms.Bounds

/-! # The smallest four-term exceptional locus -/

namespace OAI.NumberTheory.Vojta.Unbounded

open Four

/-- The smallest four-term exceptional locus and computability of its equations. -/
public theorem minimal_four_term_exception :
  (∀ c : ℝ, 1 < c → Smallest c) ∧ CanCompute toQbar bad :=
  (minimalException_of_forms LinearForms.uniformFormsBound).1

namespace Four

/-- A degree bound for the exceptional curves. -/
public theorem curve_degree_bound :
    DegreeBound (fun n => LinearForms.JetCount.exceptionalDegree 3 4 (HigherAbc.prec 3 n)) :=
  (minimalException_of_forms LinearForms.uniformFormsBound).2

end Four

end OAI.NumberTheory.Vojta.Unbounded
