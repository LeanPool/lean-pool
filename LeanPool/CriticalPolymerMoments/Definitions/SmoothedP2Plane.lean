/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import LeanPool.CriticalPolymerMoments.Definitions.Disorder
public import LeanPool.CriticalPolymerMoments.Definitions.PointToPlane
public import LeanPool.CriticalPolymerMoments.Definitions.Site
public import LeanPool.CriticalPolymerMoments.Definitions.SrwKernel

/-!
`Z_{s,n}(x) = Z_{s,n}(q_s^{(x)}, 1) = ∑_y q_s(y − x) Z_{s,n}(y)` (§2.1): disorder removed up to
time `s`, the walk still started at `x` at time `0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped CompactlySupported Distributions BoundedContinuousFunction ENNReal Pointwise

namespace Critical2DKPZ

/-- `Z_{s,n}(x) = Z_{s,n}(q_s^{(x)}, 1) = ∑_y q_s(y − x) Z_{s,n}(y)` (§2.1): disorder removed up
to time `s`, the walk still started at `x` at time `0`. -/
def smoothedP2Plane (β : ℝ) (s n : ℕ) (x : Site) (ω : Disorder) : ℝ :=
  ∑' y : Site, srwKernel s (y - x) * pointToPlane β s (n - s) y ω

end Critical2DKPZ

end

end
