/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPFluctuations.Curvature.Profile.Double.Doubling
import LeanPool.FPPFluctuations.Curvature.Lower.Angle.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Upper.Theorem.Useful
import LeanPool.FPPFluctuations.Curvature.Profile.Double.FlatMean

/-! Unconditional exports for CE-DOUBLE. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- d:doubling (pl:2255–2257). -/
theorem slopeCost_deriv_adjacent_doubling_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    Differentiable ℝ (slopeCost μ) ∧ Continuous (deriv (slopeCost μ)) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t u : ℝ, 0 < u → -(3 / 2 : ℝ) ≤ t - u → t + u ≤ 3 / 2 →
      0 < deriv (slopeCost μ) t - deriv (slopeCost μ) (t - u) ∧
      0 < deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t ∧
      deriv (slopeCost μ) t - deriv (slopeCost μ) (t - u) ≤
        C * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t) ∧
      deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t ≤
        C * (deriv (slopeCost μ) t - deriv (slopeCost μ) (t - u)) := by
  exact @slopeCost_deriv_adjacent_doubling_of_useful_of_inputs
    @strictConvex_timeConstant_of_useful
    @exists_abs_deriv_slopeCost_le_of_useful
    @scaleR_growth
    @envelopeB_le_mul_scaleR
    @measure_abs_passageTime_round_sub_gt_le_envelopeB
    @measure_passageTime_lt_sub_scaleR
    F _ hU P _ hP μ hμ

/-- d:nonnegative / d:mean0 (pl:2268–2274), with the finiteness of all moments. -/
theorem flat_mean_nonneg_posPart_le_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 7 / 4 → ∀ s : ℕ, 2 ≤ s → ∀ a a' x : ℤ, |a' - a| = s →
      (∀ k : ℕ, Integrable
        (fun ω => |(regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal| ^ k) P) ∧
      0 ≤ ∫ ω, (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P ∧
      ∫ ω, max 0 (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P ≤
        C * scaleR μ s t := by
  exact @flat_mean_nonneg_posPart_le_of_useful_of_inputs
    @strictConvex_timeConstant_of_useful
    @exists_abs_deriv_slopeCost_le_of_useful
    @scaleR_growth
    @envelopeB_le_mul_scaleR
    @measure_abs_passageTime_round_sub_gt_le_envelopeB
    F _ hU P _ hP μ hμ

end FPPCurvature
