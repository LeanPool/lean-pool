/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalKPZ.SHF.Existence.CriticalSHFExistence
public import LeanPool.CriticalKPZ.SHF.Positivity.HeatPairingEhrhard
public import LeanPool.CriticalKPZ.SHF.Symmetries.DenseSHFAssembly
public import LeanPool.CriticalKPZ.SHF.TimeContinuity.DiscreteModulusAssembly
public import LeanPool.CriticalKPZ.SHF.TimeContinuity.LimitPassage
public import LeanPool.CriticalKPZ.SHF.Tsai.KernelEstimateUniquenessClosure
public import LeanPool.CriticalPolymerMoments.SHF.Limit.FlatBound
public import LeanPool.CriticalPolymerMoments.SHF.Limit.PolymerSixthMoment
public import LeanPool.CriticalKPZ.SHF.Flow.SmoothedProductCutoffTail
public import LeanPool.CriticalKPZ.SHF.Flow.DenseSubsequenceProductLimit
public import LeanPool.CriticalKPZ.SHF.Flow.DenseSHFSubsequenceLimits
public import LeanPool.CriticalKPZ.SHF.Flow.ApproximateFlowFromSlabComparisons
public import LeanPool.CriticalKPZ.SHF.Flow.PairingSlabComparison
public import LeanPool.CriticalKPZ.SHF.Flow.MollifiedProductSlabComparison
public import LeanPool.CriticalKPZ.SHF.Flow.MomentKernelTwoSemigroup
public import LeanPool.CriticalKPZ.LocalSobolev.Inputs
public import LeanPool.CriticalKPZ.NonGaussian.Inputs

import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! # Critical stochastic heat flow from polymer moment limits

Fixed-time and moving-time polymer moment convergence yield the existence and symmetries of the
critical stochastic heat flow, as well as its dense-time moment properties. -/

open EhrhardGaussian


@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped CompactlySupported BoundedContinuousFunction ENNReal Topology

universe u

namespace Critical2DKPZ.Assembly

open Critical2DKPZ.SHF.Limit Critical2DKPZ.SHF.Tsai Critical2DKPZ.SHF.Existence
  Critical2DKPZ.SHF.Symmetries

/-- Flat polymer measures have uniformly bounded integrable sixth moments. -/
theorem flatSixthMomentBound (ϑ : ℝ) : SHF.Flow.FlatSixthMomentBound ϑ := by
  intro χ τ T hτ
  obtain ⟨C, hC⟩ := polymerMeasure_flat_sixth_moment_le ϑ χ (T := T) hτ
  exact ⟨C, hC.mono fun N hN s t hs hst ht =>
    ⟨integrable_flat_polymerMeasure_pow ϑ N s t χ 6, hN s t hs hst ht⟩⟩

/-- Polymer moment convergence makes every countable-time subsequential polymer limit a dense
stochastic heat flow. -/
theorem isDenseSHF_of_subseqLimit_of_moment_limit (ϑ : ℝ) (hMoment : SHF.Flow.PolymerMomentLimit ϑ)
    (D : Set ℝ) (hD : D.Countable) (hD0 : ∀ s ∈ D, 0 ≤ s) (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℝ → ℝ → Ω → Measure (Plane × Plane)) (hZ : IsPolymerSubseqLimit ϑ D ψ P Z) :
    IsDenseSHF (ϑ - Real.eulerMascheroniConstant) D P Z :=
  SHF.Flow.isDenseSHF_of_isPolymerSubseqLimit_of ϑ hMoment
    (flatSixthMomentBound ϑ) (SHF.Flow.momentKernel_two_semigroup _) D hD hD0 ψ hψ P Z hZ

/-- Fixed-time polymer moment convergence implies existence of a critical stochastic heat flow. -/
theorem exists_isCriticalSHF_of_moment_limit (ϑ : ℝ) (hMoment : SHF.Flow.PolymerMomentLimit ϑ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : ℝ → ℝ → Ω → Measure (Plane × Plane)), IsCriticalSHF ϑ P Z :=
  let ⟨Ω, mΩ, P, hP, Z, hZ, _⟩ := exists_isCriticalSHF_isDenseSHF_of ϑ
    (fun D hD hD0 ψ hψ => isDenseSHF_of_subseqLimit_of_moment_limit ϑ hMoment D hD hD0 ψ hψ)
    (fun B hB D hDB hdense => isDenseSHF_fdd_eq _ B hB D hDB hdense)
  ⟨Ω, mΩ, P, hP, Z, hZ⟩

/-- Fixed-time and moving-time polymer moment limits give the symmetries of a critical stochastic
heat flow. -/
theorem shfSymmetriesAt_of_moment_limits (hMoment : ∀ ϑ, SHF.Flow.PolymerMomentLimit ϑ)
    (ϑ : ℝ) (hMoving : SHF.TimeContinuity.PolymerMovingMomentLimit ϑ)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℝ → ℝ → Ω → Measure (Plane × Plane)) (hZ : IsCriticalSHF ϑ P Z) :
    LocalSobolev.ShfSymmetriesAt ϑ P Z :=
  shf_symmetries_of ϑ P Z hZ
    (fun _ B hB D hDB hdense => isDenseSHF_fdd_eq _ B hB D hDB hdense)
    (fun _ B hB D hDB hdense => isDenseSHF_fdd_eq _ B hB D hDB hdense)
    (fun ϑ' => exists_isCriticalSHF_isDenseSHF_of ϑ'
      (fun D hD hD0 ψ hψ =>
        isDenseSHF_of_subseqLimit_of_moment_limit ϑ' (hMoment ϑ') D hD hD0 ψ hψ)
      (fun B hB D hDB hdense => isDenseSHF_fdd_eq _ B hB D hDB hdense))
    (fun Φ _ _ hτ => SHF.TimeContinuity.isCriticalSHF_L2_modulus_of ϑ P Z hZ Φ hτ
      (SHF.TimeContinuity.polymerMeasure_L2_modulus_of ϑ hMoving Φ hτ))
    (fun s t δ x h₀ hs hst hδ =>
      SHF.Positivity.isCriticalSHF_heat_pairing_pos_isEhrhardType ϑ P Z hZ s t δ x h₀ hs hst hδ)

/-- Fixed-time polymer moment convergence gives the dense-time moment properties of a critical
stochastic heat flow. -/
theorem denseSHFAt_of_moment_limit (ϑ : ℝ) (hMoment : SHF.Flow.PolymerMomentLimit ϑ)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℝ → ℝ → Ω → Measure (Plane × Plane)) (hZ : IsCriticalSHF ϑ P Z) :
    NonGaussian.DenseSHFAt ϑ P Z :=
  ((isCriticalSHF_iff_isDenseSHF_of ϑ
    (fun B hB D hDB hdense => isDenseSHF_fdd_eq _ B hB D hDB hdense)
    (exists_isCriticalSHF_isDenseSHF_of ϑ
      (fun D hD hD0 ψ hψ => isDenseSHF_of_subseqLimit_of_moment_limit ϑ hMoment D hD hD0 ψ hψ)
      (fun B hB D hDB hdense => isDenseSHF_fdd_eq _ B hB D hDB hdense)) P Z).mp hZ).2.2

end Critical2DKPZ.Assembly

end

end
