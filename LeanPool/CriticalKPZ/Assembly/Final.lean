/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalKPZ.Assembly.RouteT
public import LeanPool.CriticalPolymerMoments


/-! # Existence and symmetries of the critical stochastic heat flow

Pooled polymer moment limits yield the existence, symmetries and dense-time moment properties of the
critical stochastic heat flow. -/

open EhrhardGaussian


@[expose] public section

noncomputable section

open MeasureTheory

universe u

namespace Critical2DKPZ.Assembly

/-- A critical stochastic heat flow exists for every parameter. -/
theorem exists_isCriticalSHF (ϑ : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : ℝ → ℝ → Ω → Measure (Plane × Plane)), IsCriticalSHF ϑ P Z :=
  exists_isCriticalSHF_of_moment_limit ϑ (SHF.Moments.criticalPolymerMomentLimit ϑ)

/-- Every critical stochastic heat flow has the stated translation, scaling and reversal symmetries.
-/
theorem shfSymmetriesAt (ϑ : ℝ) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℝ → ℝ → Ω → Measure (Plane × Plane))
    (hZ : IsCriticalSHF ϑ P Z) : LocalSobolev.ShfSymmetriesAt ϑ P Z :=
  shfSymmetriesAt_of_moment_limits SHF.Moments.criticalPolymerMomentLimit ϑ
    (SHF.Moments.criticalPolymerMovingMomentLimit ϑ) P Z hZ

/-- Every critical stochastic heat flow satisfies the dense-time moment properties. -/
theorem denseSHFAt (ϑ : ℝ) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℝ → ℝ → Ω → Measure (Plane × Plane))
    (hZ : IsCriticalSHF ϑ P Z) : NonGaussian.DenseSHFAt ϑ P Z :=
  denseSHFAt_of_moment_limit ϑ (SHF.Moments.criticalPolymerMomentLimit ϑ) P Z hZ

end Critical2DKPZ.Assembly

end

end
