/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Cover
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Crowd.Finw09
import LeanPool.FPPFluctuations.Curvature.Profile.Mass.Moment

/-! Unconditional exports for CE-MASS. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- k:mass / k:mom (pl:2692–2697): start heights in `[h, h + H W_s]` on the face `a` of the strip
`[a, a + s]`, crossings of reduced cost at most `H Q_s`, supremum over finite vertex sets. -/
theorem crossing_coverMass_moment_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU :
UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (d : ℝ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 1 ≤ s → ∀ a : ℤ, ∀ h H : ℝ, 1 ≤ H →
      Measurable (fun ω => ⨆ V : Finset (Vertex 1), ENNReal.ofReal (fracCoverMass V
        (crossingSupports (tangentLine μ t (deriv (slopeCost μ) t)) ω a s
          {y : ℤ | h ≤ y ∧ (y : ℝ) ≤ h + H * scaleW μ s t} V (H * scaleR μ s t)))) ∧
      ∫⁻ ω, (⨆ V : Finset (Vertex 1), ENNReal.ofReal (fracCoverMass V
        (crossingSupports (tangentLine μ t (deriv (slopeCost μ) t)) ω a s
          {y : ℤ | h ≤ y ∧ (y : ℝ) ≤ h + H * scaleW μ s t} V (H * scaleR μ s t)))) ^ d ∂P ≤
          ENNReal.ofReal (C * (1 + H) ^ (3 * d)) := by
  exact @crossing_coverMass_moment_of_useful_of_inputs
    @disjoint_crossings_crowd_of_useful
    @scaleR_growth
    F _ hU P _ hP μ hμ d hd

end FPPCurvature
