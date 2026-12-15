/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import LeanPool.FPPFluctuations.Provider.VariancePassageTimeLeRpowOfIsWhiteNoise
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Assumption.IsLocalDensity
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Configurations.WhiteNoiseConfig
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Configurations.WhiteNoiseConfigAgreeOn
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Configurations.WhiteNoiseConfigInstMeasurableSpace
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Configurations.WhiteNoiseConfigIsMovedBy
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Curves.PassageTime
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Noise.IsWhiteNoise
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Space.EOne
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Space.Pt


/-!
# `FPPFluctuations.variance_passageTime_le_rpow_of_isWhiteNoise`

Based on frozen anchor A3 in the `IsotropicVariance` vocabulary of Armstrong–Bou-Rabee.
The variance proof applies to general probability spaces.
Source: `paper/growth.tex`, Theorem `main`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPFluctuations

open IsotropicVariance

/-- **Theorem A, variance bound** (`paper/growth.tex`, Theorem `main`, line 67, "In particular `Var
T_s ≤ C′ s^{2/3}`"), for Gaussian white noise. Let `W` be white noise on the plane `Pt 1 = ℝ²`,
defined on a probability space, and let the density `ρ` satisfy Assumption A of
Armstrong–Bou-Rabee (`IsLocalDensity`: jointly measurable, bounded between two positive constants,
determined at each point by the noise in the closed unit ball about it, and equivariant under
translations and rotations). Write `T(0, x)` for the passage time `passageTime`, the infimum over
rectifiable curves from `0` to `x` of the integral of `ρ` along the curve. Then there is `C` such
that, for every `s ≥ 1`, `T(0, s e₁)` is a random variable with variance at most `C s^{2/3}`. -/
theorem variance_passageTime_le_rpow_of_isWhiteNoise {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → WhiteNoiseConfig (Pt 1)} (hW : IsWhiteNoise W P)
    {ρ : WhiteNoiseConfig (Pt 1) → Pt 1 → ℝ}
    (hρ : IsLocalDensity WhiteNoiseConfig.AgreeOn WhiteNoiseConfig.IsMovedBy ρ) :
    ∃ C : ℝ, ∀ s : ℝ, 1 ≤ s →
      AEMeasurable (fun ω => passageTime (ρ (W ω)) 0 (s • e₁)) P ∧
        evariance (fun ω => passageTime (ρ (W ω)) 0 (s • e₁)) P ≤
          ENNReal.ofReal (C * s ^ ((2 : ℝ) / 3)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FPPFluctuations.Provider.variance_passageTime_le_rpow_of_isWhiteNoise hW hρ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end FPPFluctuations
-- FROZEN_ANCHOR_SUFFIX_END
