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
public import LeanPool.CriticalPolymerMoments.Definitions.DisorderLaw
public import LeanPool.CriticalPolymerMoments.Definitions.DisorderLawIsProbabilityMeasure
public import LeanPool.CriticalKPZ.Definitions.KpzLatticeReversed
public import LeanPool.CriticalKPZ.Definitions.KpzLatticeReversedReg
public import LeanPool.CriticalPolymerMoments.Definitions.Plane
public import LeanPool.CriticalPolymerMoments.Definitions.TestFn
import LeanPool.CriticalKPZ.Provider.BlockMoments
import LeanPool.CriticalKPZ.Provider.PropVD
import LeanPool.CriticalKPZ.Blocks.OpenDiscrepancyStringBounds
import LeanPool.CriticalKPZ.OnePoint.BlockRatioOriginalLawEstimates
import LeanPool.CriticalKPZ.FutureProfiles.ProfileEstimates
import LeanPool.CriticalKPZ.FutureProfiles.ProfileOrigin
import LeanPool.CriticalKPZ.FutureProfiles.LogTailsOrigin
import LeanPool.CriticalKPZ.FutureProfiles.AdaptiveLeftTail
import LeanPool.CriticalKPZ.Smoothing.LatticeSmoothingRescaling


/-! # Approximation with a general terminal profile

The lattice estimate of [Lemma 5.3](https://arxiv.org/html/2610.31614v1#S5.Thmtheorem3)
supplies the rate used in equation (5.13). The proof uses geometric block moments,
the one-point moment comparison and the smoothing estimate for a unit time interval.
-/

open EhrhardGaussian


@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped CompactlySupported Distributions BoundedContinuousFunction ENNReal Pointwise

namespace Critical2DKPZ.Provider

/-- The tested reversed lattice field and its temporal regularization satisfy the asymptotic
L² bound of Lemma 5.3 with rate `|log δ| ^ (-1 / 40)`. The constants are chosen for the given
full initial profile and test function. They are uniform on the indicated compact time-gap and
critical parameter intervals. -/
theorem lem_extension_approximation (h₀ : Plane →ᵇ ℝ) (φ : TestFn) (a b A : ℝ)
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ C δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₁ →
      ∀ ϑ ∈ Set.Icc (-A) A, ∀ t T : ℝ, 0 ≤ t → T - t ∈ Set.Icc a b →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
          eLpNorm (fun ω => ∫ x, φ x *
            (kpzLatticeReversed ϑ N t T h₀ x ω - kpzLatticeReversedReg ϑ N t T δ h₀ x ω))
            2 disorderLaw ≤ ENNReal.ofReal (C * |Real.log δ| ^ (-(1 : ℝ) / 40) + ε) := by
  have hC6 : OnePoint.BlockMomentsBound := fun A ρ₀ ρ₁ hρ =>
    Critical2DKPZ.Provider.blockMoments A ρ₀ ρ₁ hρ
  have hDiscrepancyStringInput : FutureProfiles.OpenStringBound := fun A =>
    Critical2DKPZ.Blocks.openDiscrepancyMass_sq_integral_le A
  have hBlockRatioInput : FutureProfiles.RatioBoundP := fun A =>
    OnePoint.blockGoodSet_compl_and_ratio_bound_of hC6 A
  have hPE : FutureProfiles.ProfileEstimatesBound := fun A =>
    FutureProfiles.profile_estimates_of hDiscrepancyStringInput hBlockRatioInput A
  have hO : FutureProfiles.PropPFOriginBound := fun A =>
    FutureProfiles.prop_PF_origin_of hDiscrepancyStringInput hPE A
  have hTail : FutureProfiles.LogProfileTailBound := fun A =>
    FutureProfiles.log_profile_tail_le_of hPE A
  have hL : FutureProfiles.LogTailsOriginBound := fun A =>
    FutureProfiles.logTails_origin_of hTail A
  exact Critical2DKPZ.Smoothing.lem_extension_approximation_of
    (fun A => Critical2DKPZ.Provider.prop_VD A) hO hL h₀ φ a b A ha hab

end Critical2DKPZ.Provider

end

end
