/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Curvature.Upper.Smooth.Regularity
import LeanPool.FPPFluctuations.Curvature.Upper.Force.Useful

/-! # Time constant regularity and the vertical slope bound under a useful law. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

/-- (u:smoothness) (pl:1223–1226) and the `C^{1,1/2-ε}` sentence. -/
theorem secondDiff_le_rpow_and_isC1HolderOnCircle (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ε : ℝ) (hε : 0 < ε)
    (hε' : ε < 1 / 2) :
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
      secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)) ∧
    IsC1HolderOnCircle μ (1 / 2 - ε) ∧
    (∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε) := by
  exact secondDiff_le_rpow_and_isC1HolderOnCircle_of_inputs @le_mul_scaleR_mul_envelopeB_pow_three
    F hF P hP μ hμ ε hε hε'

/-- (u:vert) (pl:1270–1276): `|g'(t)| ≤ μ(e₂) − 4κ` uniformly for `|t| ≤ 1`. -/
theorem exists_abs_deriv_slopeCost_le_vertical (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t| ≤ 1 →
      DifferentiableAt ℝ (slopeCost μ) t ∧
      |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - 4 * κ := by
  exact exists_abs_deriv_slopeCost_le_vertical_of_inputs @le_mul_scaleR_mul_envelopeB_pow_three
    F hF P hP μ hμ

end FPPCurvature
