/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Walks
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
import LeanPool.FPPFluctuations.Curvature.Profile.Many.Region
import LeanPool.FPPFluctuations.Curvature.Profile.AllWalk.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Many.Crossings
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08

/-! Unconditional exports for CE-MANY. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- d:region / d:span (pl:2373–2378). -/
theorem region_reducedCost_span_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
      ∀ k D v : ℝ, 1 ≤ k → 1 ≤ D → 1 ≤ v → ∀ a b : ℝ,
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          (∀ z ∈ π.support, a ≤ z.1 ∧ (z.1 : ℝ) ≤ a + k * s ∧
            b ≤ lineOffset t 0 z ∧ lineOffset t 0 z ≤ b + D * k * scaleW μ s t) ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * transverseSpan t π / scaleR μ s t - C * v * k * scaleR μ s t} ≤
        ENNReal.ofReal (C * (1 + D) * k ^ 2 * Real.exp (-(c * v * k))) := by
  exact @region_reducedCost_span_of_useful_of_inputs
    @allwalk_reducedCost_lower_of_useful
    F _ hU P _ hP μ hμ

/-- d:many / d:fast (pl:2385–2391): plane walks from a height interval of length `W_s` on the
column `a` to the column `a + s`. -/
theorem many_reducedCost_lower_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 1 ≤ s → ∀ a : ℤ, ∀ h : ℝ,
      (∀ k : ℝ, 1 ≤ k → k ≤ s →
        P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
            x.1 = a ∧ h ≤ x.2 0 ∧ (x.2 0 : ℝ) ≤ h + scaleW μ s t ∧ y.1 = a + s ∧
            reducedCost μ t (deriv (slopeCost μ) t) ω π <
              c * |lineOffset t 0 (y - x)| / scaleR μ (s / k) t - C * k * scaleR μ (s / k) t} ≤
          ENNReal.ofReal (C * Real.exp (-(c * k)))) ∧
      (∀ v : ℝ, 1 ≤ v →
        P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
            x.1 = a ∧ h ≤ x.2 0 ∧ (x.2 0 : ℝ) ≤ h + scaleW μ s t ∧ y.1 = a + s ∧
            reducedCost μ t (deriv (slopeCost μ) t) ω π <
              c * |lineOffset t 0 (y - x)| / scaleR μ s t - C * v * scaleR μ s t} ≤
          ENNReal.ofReal (C * Real.exp (-(c * v)))) := by
  exact @many_reducedCost_lower_of_useful_of_inputs
    @allwalk_reducedCost_lower_of_useful
    @scaleR_growth
    F _ hU P _ hP μ hμ

end FPPCurvature
