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
public import LeanPool.CriticalPolymerMoments.Definitions.CellAverage
public import LeanPool.CriticalPolymerMoments.Definitions.CriticalBeta
public import LeanPool.CriticalPolymerMoments.Definitions.Disorder
public import LeanPool.CriticalPolymerMoments.Definitions.DisorderLaw
public import LeanPool.CriticalPolymerMoments.Definitions.DisorderLawIsProbabilityMeasure
public import LeanPool.CriticalPolymerMoments.Definitions.EvenCeil
public import LeanPool.CriticalPolymerMoments.Definitions.LatticePoint
public import LeanPool.CriticalPolymerMoments.Definitions.Plane
public import LeanPool.CriticalPolymerMoments.Definitions.ProfileP2Fun
public import LeanPool.CriticalPolymerMoments.Definitions.SrwKernel

/-! The reversed lattice field with initial disorder removed. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped CompactlySupported Distributions BoundedContinuousFunction ENNReal Pointwise

namespace Critical2DKPZ

/-- Reversed lattice field with initial disorder removed,
`ℋ^{(N;δ)}_{t,T}(x, h₀) = log Z_{[N(t+δ)],[NT]}(q_{[δN]}^{(x_N)}, f_N) − E log
Z_{[N(t+δ)],[NT]}(q_{[δN]}^{(x_N)}, 1)`
(§5). -/
def kpzLatticeReversedReg (ϑ : ℝ) (N : ℕ) (t T δ : ℝ) (h₀ : Plane →ᵇ ℝ) (x : Plane) (ω : Disorder) :
    ℝ :=
  Real.log (profileP2Fun (criticalBeta ϑ N) (evenCeil (N * (t + δ))) (evenCeil (N * T))
      (fun w => srwKernel (evenCeil (δ * N)) (w - latticePoint N x)) (cellAverage N fun y =>
        Real.exp (h₀ y)) ω) -
    ∫ ω', Real.log (profileP2Fun (criticalBeta ϑ N) (evenCeil (N * (t + δ))) (evenCeil (N * T))
      (fun w => srwKernel (evenCeil (δ * N)) (w - latticePoint N x)) (fun _ => 1) ω') ∂disorderLaw

end Critical2DKPZ

end

end
