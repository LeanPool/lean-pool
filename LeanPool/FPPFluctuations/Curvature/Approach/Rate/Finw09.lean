/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Rate.Main
import LeanPool.FPPFluctuations.Curvature.Approach.Trial.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Many.Finw08

/-! Unconditional exports for CK-RATE. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- The probability estimates of the proof of e:make: a band of `b ≤ ρ/2` layers and a
deterministic saving `h ∈ [2M₀Q_r, H_max Q_r]` such that the decreasing event "some segment in `P₀`
saves at least `h`" has probability at least `1/C_F`, and given it the three conclusions of e:make
fail with probability at most `ξ/2` (pl:3864–3896). -/
theorem approach_rate_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ M₀ : ℝ, 1 ≤ M₀ → ∀ ξ : ℝ, 0 < ξ → ∃ Hmax CF : ℝ, 0 < Hmax ∧ 1 ≤ CF ∧ ∃ k₀ ρ₀ : ℕ,
    ∃ (b : ℕ → ℝ → ℕ → ℕ) (hgt : ℕ → ℝ → ℕ → ℝ),
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ ρ : ℕ, ρ₀ ≤ ρ →
      ((ρ * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      1 ≤ b k t ρ ∧ 2 * b k t ρ ≤ ρ ∧
      2 * M₀ * scaleR μ (ρ * k ^ 19 : ℕ) t ≤ hgt k t ρ ∧
      hgt k t ρ ≤ Hmax * scaleR μ (ρ * k ^ 19 : ℕ) t ∧
      ∀ κ y : ℤ,
        ENNReal.ofReal CF⁻¹ ≤ P {ω | ∃ (u v : Vertex 1) (π : (latticeGraph 1).Walk u v),
          IsSegmentIn (k ^ 19) κ (κ + b k t ρ) (bandRegion μ t (k ^ 19) ρ (b k t ρ) κ y 1) π ∧
          hgt k t ρ ≤ -reducedCost μ t (deriv (slopeCost μ) t) ω π} ∧
        P ({ω | ∃ (u v : Vertex 1) (π : (latticeGraph 1).Walk u v),
            IsSegmentIn (k ^ 19) κ (κ + b k t ρ) (bandRegion μ t (k ^ 19) ρ (b k t ρ) κ y 1) π ∧
            hgt k t ρ ≤ -reducedCost μ t (deriv (slopeCost μ) t) ω π} ∩
          {ω | ¬ MakeGood μ t (k ^ 19) ρ (b k t ρ) κ y (hgt k t ρ) Hmax M₀ ω}) ≤
        ENNReal.ofReal (ξ / 2) * P {ω | ∃ (u v : Vertex 1) (π : (latticeGraph 1).Walk u v),
          IsSegmentIn (k ^ 19) κ (κ + b k t ρ) (bandRegion μ t (k ^ 19) ρ (b k t ρ) κ y 1) π ∧
          hgt k t ρ ≤ -reducedCost μ t (deriv (slopeCost μ) t) ω π} := by
  exact @approach_rate_of_useful_of_inputs
    @layered_trial_of_useful
    @region_reducedCost_span_of_useful
    @scaleR_growth
    F _ hU P _ hP μ hμ

end FPPCurvature
