/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalKPZ.Definitions.IsCriticalSHF
public import LeanPool.CriticalPolymerMoments.Definitions.Plane

public import LeanPool.CriticalKPZ.Assembly.Final


/-! # Existence of the critical stochastic heat flow

The existence assertion of Theorem A in [Berger et al., *The Critical 2D KPZ Process*]
(https://arxiv.org/abs/2610.31614v1) follows from polymer moment convergence, tightness,
dense-time uniqueness and extension to all times. The convergence quantified in
`IsCriticalSHF` uses fixed critical tuning and independent standard Gaussian disorder.
-/

open EhrhardGaussian


@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped CompactlySupported Distributions BoundedContinuousFunction ENNReal Pointwise

namespace Critical2DKPZ.Provider

/-- For every parameter ϑ there is a critical two-dimensional stochastic heat flow (Theorem A of the
paper). -/
theorem exists_isCriticalSHF (ϑ : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : ℝ → ℝ → Ω → Measure (Plane × Plane)), IsCriticalSHF ϑ P Z :=
  Assembly.exists_isCriticalSHF ϑ

end Critical2DKPZ.Provider

end

end
