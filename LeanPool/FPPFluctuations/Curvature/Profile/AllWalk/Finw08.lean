/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates.Frame
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Curvature.Profile.AllWalk.Estimate
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Windows.Local

/-! Unconditional exports for CE-ALLWALK. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- d:allwalk / d:amp (pl:2325–2331): walks from a rectangle `[a, a+m] × [b, b+W_m]` in
coordinates `(v₁, P(v))`; second conjunct: the rectangle containing the final point. -/
theorem allwalk_reducedCost_lower_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ m : ℝ, 1 ≤ m → ∀ a b : ℝ,
      ∀ v : ℝ, 1 ≤ v →
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          a ≤ x.1 ∧ (x.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 x ∧ lineOffset t 0 x ≤ b + scaleW μ m t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * |lineOffset t 0 (y - x)| / scaleR μ m t +
            c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
            C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v))) ∧
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          a ≤ y.1 ∧ (y.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 y ∧ lineOffset t 0 y ≤ b + scaleW μ m t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * |lineOffset t 0 (y - x)| / scaleR μ m t +
            c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
            C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v))) := by
  exact @allwalk_reducedCost_lower_of_useful_of_inputs
    @tangent_secondDiff_scaleR_powers_of_useful
    @scaleR_growth
    @width_bounds_and_abs_symmSecant_sub_le
    @measure_pair_tail_of_abs_le
    @measure_free_connect_of_abs_le
    F _ hU P _ hP μ hμ

end FPPCurvature
