/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.Dual
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Curvature.Profile.Strip.Finishing
import LeanPool.FPPFluctuations.Curvature.Lower.Angle.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Assembly.Finw08

/-! Unconditional exports for CE-STRIP. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- g:strip (pl:2454–2456): for pairs on opposite faces with physical slope at most `M`. -/
theorem measure_stripTime_sub_passageTime_stretched_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (M : ℝ) :
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ x y : Vertex 1, x.1 + 2 ≤ y.1 →
      |((y.2 0 - x.2 0 : ℤ) : ℝ)| ≤ M * ((y.1 - x.1 : ℤ) : ℝ) → ∀ v : ℝ, 1 ≤ v →
      P {ω | v < (stripTime x.1 y.1 ω x y).toReal - (passageTime ω x y : ℝ)} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))) := by
  exact @measure_stripTime_sub_passageTime_stretched_of_useful_of_inputs
    @strictConvex_timeConstant_of_useful
    @isC1HolderOnCircle_half
    F _ hU P _ hP μ hμ M

end FPPCurvature
