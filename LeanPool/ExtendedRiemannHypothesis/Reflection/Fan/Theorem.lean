/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Reflection.Fan.Splitting
import LeanPool.ExtendedRiemannHypothesis.Reflection.Fan.Compose
import LeanPool.ExtendedRiemannHypothesis.Reflection.Fan.Binary

/-! # Splitting directional signals in a fan -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

/-- Integer splitting theorem. -/
public theorem splitting : SplittingThm := by
  intro K _ _
  obtain ⟨C, h⟩ := binary K
  exact ⟨max 10000 C, fun Q hQ =>
    splitting_of_binary (max_le_iff.mp hQ).1 (h Q (max_le_iff.mp hQ).2)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
