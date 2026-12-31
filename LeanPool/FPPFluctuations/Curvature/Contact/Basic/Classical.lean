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
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.Point
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.Classical.Passage

/-! Classical planar passage-time estimates under hypothesis (U). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- `b:length` (pl:239–242), Kesten's length bound. -/
theorem measure_exists_long_cheap_path_le_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) :
    ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
        ∀ (x : Vertex 1) (l : ℕ),
          P {ω | ∃ (y : Vertex 1) (γ : (latticeGraph 1).Walk x y), γ.IsPath ∧ l ≤ γ.length ∧
              (walkCost ω γ : ℝ) ≤ c₁ * γ.length} ≤
            ENNReal.ofReal (C * Real.exp (-(c₂ * l))) := by
  exact measure_exists_isPath_walkCost_le_mul_length_le F hU.assumptionW.2

/-- `b:pres` (pl:243–246), prescribed trails. -/
theorem measure_walkCost_gt_le_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
      IsIIDWeights P F → ∀ {x y : Vertex 1} (γ : (latticeGraph 1).Walk x y), γ.IsTrail →
        ∀ s : ℝ, 0 ≤ s →
          P {ω | C * γ.length + s < (walkCost ω γ : ℝ)} ≤
            ENNReal.ofReal (C * Real.exp (-(c * (γ.length + s)))) := by
  exact measure_walkCost_gt_le F hU.exp_moment

/-- `b:ordinary`, `b:tail` (pl:250–253). -/
theorem measure_abs_passageTime_sub_integral_gt_le_of_useful (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ x y : Vertex 1, x ≠ y → ∀ v : ℝ, 1 ≤ v →
        P {ω | C * (Real.sqrt (‖point y - point x‖ * v) + v) <
            |(passageTime ω x y : ℝ) - ∫ ω', (passageTime ω' x y : ℝ) ∂P|} ≤
          ENNReal.ofReal (Real.exp (-v)) := by
  exact measure_abs_passageTime_sub_integral_gt_le F hU.assumptionW

/-- `b:ordinary`, `b:mean` (pl:254) in the landed form `√n · log(2+n)` (weaker than the source's
`√(n log(2+n))` by `√log`; finding A-F1: every consumer uses this form). -/
theorem integral_passageTime_sub_timeConstant_bounds_of_useful (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ x y : Vertex 1, x ≠ y →
        μ.val (point y - point x) ≤ ∫ ω, (passageTime ω x y : ℝ) ∂P ∧
          ∫ ω, (passageTime ω x y : ℝ) ∂P ≤ μ.val (point y - point x) +
            C * Real.sqrt ‖point y - point x‖ * Real.log (2 + ‖point y - point x‖) := by
  exact integral_passageTime_sub_timeConstant_bounds F hU.assumptionW

end FPPCurvature
