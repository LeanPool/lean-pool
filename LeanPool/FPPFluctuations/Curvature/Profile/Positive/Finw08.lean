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
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Curvature.Profile.Positive.Bounds
import LeanPool.FPPFluctuations.Curvature.Profile.Double.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Many.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Lower.Strip.Useful
import LeanPool.FPPFluctuations.Curvature.Lower.Angle.Finw08
import LeanPool.FPPFluctuations.Curvature.Upper.Theorem.Useful

/-! Unconditional exports for CE-POSITIVE. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- d:positive / d:mean (pl:2399–2403), first sentence: the free-endpoint flat minimum
`X_s = F_{s,p}(0) − s(g(t) − p t)` (d:flat), for every start and both orientations. -/
theorem flat_mean_variance_moments_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧
      (∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, N ≤ s → ∀ a a' x : ℤ, |a' - a| = s →
        (∀ᵐ ω ∂P, ∃ y : ℤ, regFlat μ t (deriv (slopeCost μ) t) a a' x ω =
            regStripCost μ t (deriv (slopeCost μ) t) a a' x y ω ∧
          regStripCost μ t (deriv (slopeCost μ) t) a a' x y ω ≠ ⊤) ∧
        Integrable (fun ω => (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal) P ∧
        c * scaleR μ s t ≤ ∫ ω, (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P ∧
        ENNReal.ofReal (c * scaleR μ s t ^ 2) ≤
          evariance (fun ω => (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal) P) ∧
      ∀ l : ℝ, 1 ≤ l → ∃ C : ℝ, 0 < C ∧
        ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, N ≤ s → ∀ a a' x : ℤ, |a' - a| = s →
          Integrable (fun ω => |(regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal| ^ l) P ∧
          ∫ ω, |(regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal| ^ l ∂P ≤
            C * scaleR μ s t ^ l := by
  exact @flat_mean_variance_moments_of_useful_of_inputs
    @flat_mean_nonneg_posPart_le_of_useful
    @many_reducedCost_lower_of_useful
    @tangent_secondDiff_scaleR_powers_of_useful
    @measure_passageTime_lt_sub_scaleR
    @scaleR_growth
    @measure_stripTime_gt_passageTime_add_le_of_useful
    @exists_abs_deriv_slopeCost_le_of_useful
    @envelopeB_le_mul_scaleR
    @measure_abs_passageTime_round_sub_gt_le_envelopeB
    F _ hU P _ hP μ hμ

end FPPCurvature
