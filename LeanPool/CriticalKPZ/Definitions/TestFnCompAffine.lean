/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import LeanPool.CriticalPolymerMoments.Definitions.Plane
public import LeanPool.CriticalPolymerMoments.Definitions.TestFn

/-! Composition of a test function with a translated linear isometry. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped CompactlySupported Distributions BoundedContinuousFunction ENNReal Pointwise

namespace Critical2DKPZ

namespace TestFn

/-- `y ↦ φ(z + R y)` (§1.3, with `R` the rotation `e^{iα}·`). -/
def compAffine (φ : TestFn) (z : Plane) (R : Plane ≃ₗᵢ[ℝ] Plane) : TestFn where
  toFun y := φ (z + R y)
  contDiff' := φ.contDiff.comp (contDiff_const.add R.contDiff)
  hasCompactSupport' := by
    have h := φ.hasCompactSupport.comp_homeomorph (R.toHomeomorph.trans (Homeomorph.addLeft z))
    convert h using 1
    funext y
    rfl
  tsupport_subset' := fun _ _ => trivial

end TestFn

end Critical2DKPZ

end

end
