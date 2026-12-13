/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import LeanPool.CriticalPolymerMoments.Definitions.Plane
public import LeanPool.CriticalPolymerMoments.Definitions.TestFn

/-! Test functions multiplied by cosine Fourier factors. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped CompactlySupported Distributions BoundedContinuousFunction ENNReal Pointwise

namespace Critical2DKPZ

namespace TestFn

/-- `x ↦ χ x cos ⟪ξ, x⟫`. -/
def mulCos (χ : TestFn) (ξ : Plane) : TestFn where
  toFun x := χ x * Real.cos (inner ℝ ξ x)
  contDiff' := χ.contDiff.mul (Real.contDiff_cos.comp (innerSL ℝ ξ).contDiff)
  hasCompactSupport' := χ.hasCompactSupport.mul_right
  tsupport_subset' := fun _ _ => trivial

end TestFn

end Critical2DKPZ

end

end
