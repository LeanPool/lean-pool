/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import Mathlib.Analysis.Distribution.Distribution
public import LeanPool.CriticalPolymerMoments.Definitions.Plane

/-! The space of real distributions on the plane. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped CompactlySupported Distributions BoundedContinuousFunction ENNReal Pointwise

namespace Critical2DKPZ

/-- Real distributions on `ℝ²`. -/
@[reducible] def Distr := Distribution (⊤ : Opens Plane) ℝ ⊤

end Critical2DKPZ

end

end
