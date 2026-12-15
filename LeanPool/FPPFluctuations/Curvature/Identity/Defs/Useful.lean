/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Problem
import LeanPool.FPPFluctuations.Curvature.Upper.Smooth.Useful

/-! # Identification of the kernel price with the tangent line. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

/-- (CG-DEFS) The kernel price is the tangent line of d:tangent, by g:dual. -/
theorem kernelPrice_eq_tangentLine (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t : ℝ) (ht : |t| ≤ 5 / 4) (z : Vertex 1) :
    kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z := by
  exact kernelPrice_eq_tangentLine_of_inputs secondDiff_le_rpow_and_isC1HolderOnCircle
    F hU P hP μ hμ t ht z

end FPPCurvature
