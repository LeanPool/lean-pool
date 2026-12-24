/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Is probability density -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

/-- A nonnegative integrable real density of unit total mass. -/
def isProbabilityDensity {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ Integrable p μ ∧ (∫ x, p x ∂μ) = 1

end PathLaws.StationaryOneLevel

end
