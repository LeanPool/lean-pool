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
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Profile.PosLem.Crossing
import LeanPool.FPPFluctuations.Curvature.Profile.Positive.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Strip.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.AllWalk.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08

/-! Unconditional exports for CE-POSLEM. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- k:positive / k:pos (pl:2614–2633). -/
theorem crossing_positive_exponential_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ δ η lam b : ℝ, 0 < δ ∧ 0 < η ∧ 0 < lam ∧ 0 < b ∧ ∃ l₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ l : ℕ, l₀ ≤ l → ∀ l' : ℕ, (l' = l ∨ l' = l + 1) → ∀ a : ℤ, ∀ h δ' : ℝ, 0 < δ' → δ' ≤ δ →
      ∫⁻ ω, ⨆ (x : Vertex 1) (y : Vertex 1) (π : (latticeGraph 1).Walk x y)
          (_ : x.1 = a ∧ h ≤ x.2 0 ∧ (x.2 0 : ℝ) ≤ h + δ' * scaleW μ l t ∧ y.1 = a + l'),
          ENNReal.ofReal (Real.exp (-(lam * (reducedCost μ t (deriv (slopeCost μ) t) ω π /
            scaleR μ l t - η * |lineOffset t 0 (y - x)| / scaleW μ l t)))) ∂P ≤
        ENNReal.ofReal (Real.exp (-b)) := by
  exact @crossing_positive_exponential_of_useful_of_inputs
    @flat_mean_variance_moments_of_useful
    @profile_holder_of_useful
    @measure_stripTime_sub_passageTime_stretched_of_useful
    @allwalk_reducedCost_lower_of_useful
    @scaleR_growth
    F _ hU P _ hP μ hμ

end FPPCurvature
