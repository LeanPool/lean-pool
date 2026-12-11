/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.ProbabilityBasics.Frozen.Foundations.Liggett.IsStationaryProcess
public import LeanPool.LPPCommonDirection.ProbabilityBasics.Frozen.Foundations.Liggett.LiggettBlockProcess

/-!
# Liggett block stationary

Liggett (1.9): for each `k ≥ 1` the block process is stationary.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityBasics.Liggett

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Liggett (1.9): for each `k ≥ 1` the block process is stationary. -/
def LiggettBlockStationary (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → IsStationaryProcess μ (liggettBlockProcess X k)

end ProbabilityBasics.Liggett
