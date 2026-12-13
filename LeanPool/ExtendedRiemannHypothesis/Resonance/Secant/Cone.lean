/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module

public import LeanPool.ExtendedRiemannHypothesis.Angular.Defs

/-! Angular integral in the mirror bound. -/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

/-- Integrate the excess of the second coordinate over the first in the indicated cone. -/
def coneIntegral : ℝ :=
  ∫ P in {P : Plane | 0 < P 0 ∧ P 0 < P 1}, (P 1 - P 0) ∂angular

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
