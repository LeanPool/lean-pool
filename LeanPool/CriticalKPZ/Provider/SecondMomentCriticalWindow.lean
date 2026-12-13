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
public import LeanPool.CriticalPolymerMoments.Definitions.CriticalBeta
public import LeanPool.CriticalPolymerMoments.Definitions.CriticalSigmaSq
public import LeanPool.CriticalPolymerMoments.Definitions.DisorderLaw
public import LeanPool.CriticalPolymerMoments.Definitions.DisorderLawIsProbabilityMeasure
public import LeanPool.CriticalPolymerMoments.Definitions.EvenCeil
public import LeanPool.CriticalPolymerMoments.Definitions.PointToPlane
import LeanPool.CriticalPolymerMoments.Renewal.CumulativeUniformLimit
import LeanPool.CriticalPolymerMoments.Renewal.PolymerBridge
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! # Second moments in the critical window

The fixed-time asymptotic preceding (4.1) and the bound in (4.1) of
[Berger et al., §4.1](https://arxiv.org/html/2610.31614v1#S4.E1) follow from the critical
renewal limit and the logarithmic renewal bound, respectively.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped CompactlySupported Distributions BoundedContinuousFunction ENNReal Pointwise

namespace Critical2DKPZ.Provider

/-- The point-to-plane second moment has the positive logarithmic asymptotic at fixed positive
time stated before (4.1). Its rescaled second moment also satisfies the bound in (4.1), uniformly
for `1 ≤ k ≤ N` at fixed `ϑ`. -/
theorem secondMoment_criticalWindow (ϑ : ℝ) :
    (∀ t : ℝ, 0 < t → ∃ C : ℝ, 0 < C ∧
      Tendsto (fun N : ℕ => (∫ ω, pointToPlane (criticalBeta ϑ N) 0 (evenCeil (N * t)) 0 ω ^ 2
        ∂disorderLaw) / Real.log N) atTop (nhds C)) ∧
    (∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k ≤ N →
      criticalSigmaSq ϑ N * ∫ ω, pointToPlane (criticalBeta ϑ N) 0 k 0 ω ^ 2 ∂disorderLaw ≤
        C / Real.log (1 + (N : ℝ) / k)) := by
  constructor
  · intro t ht
    refine ⟨Renewal.scalarRenewalPrimitive (ϑ - Real.eulerMascheroniConstant) t,
      Renewal.scalarRenewalPrimitive_pos _ ht, ?_⟩
    have hlim := Renewal.tendsto_criticalRenewalFunction_evenCeil ϑ ht
    apply hlim.congr'
    filter_upwards [Renewal.eventually_freeSecondMoment_eq_criticalRenewalFunction ϑ]
      with N hN
    rw [← hN]
    rfl
  · exact Renewal.secondMoment_log_bound ϑ

end Critical2DKPZ.Provider

end

end
