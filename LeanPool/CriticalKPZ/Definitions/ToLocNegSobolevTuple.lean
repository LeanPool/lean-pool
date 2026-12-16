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
public import LeanPool.CriticalKPZ.Definitions.Distr
public import LeanPool.CriticalKPZ.Definitions.LocNegSobolevTuple
public import LeanPool.CriticalKPZ.Definitions.LocNegSobolevTupleBorelSpace
public import LeanPool.CriticalKPZ.Definitions.LocNegSobolevTupleMeasurableSpace
public import LeanPool.CriticalKPZ.Definitions.LocNegSobolevTupleTopologicalSpace

/-! View a tuple of distributions in the local negative Sobolev topology. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped CompactlySupported Distributions BoundedContinuousFunction ENNReal Pointwise

namespace Critical2DKPZ

/-- A `k`-tuple of distributions, viewed in `LocNegSobolevTuple s k`. -/
def toLocNegSobolevTuple (s : ℝ) {k : ℕ} (T : Fin k → Distr) : LocNegSobolevTuple s k := T

end Critical2DKPZ

end

end
