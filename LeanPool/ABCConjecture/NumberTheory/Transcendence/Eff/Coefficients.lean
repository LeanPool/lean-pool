/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Basic

/-! # Coefficient structures for effective period presentations -/

public section

namespace OAI.NumberTheory.Transcendence.Effective

theorem realCharZero : CharZero ℝ := inferInstance

attribute [local instance 2000] realCharZero in
theorem realAlgebraicFieldSubsemiring : SubsemiringClass (IntermediateField ℚ ℝ) ℝ :=
  inferInstance

theorem algebraicFieldSubsemiring : SubsemiringClass (IntermediateField ℚ ℂ) ℂ := inferInstance

end OAI.NumberTheory.Transcendence.Effective
