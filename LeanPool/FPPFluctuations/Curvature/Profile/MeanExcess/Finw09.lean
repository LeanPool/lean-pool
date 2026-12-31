/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.MeanExcess.Main
import LeanPool.FPPFluctuations.Curvature.Profile.Positive.Finw08

/-! Unconditional exports for CE-MEANEXCESS. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- d:positive, last sentence (pl:2403, proof pl:2414–2422 and the small-`|z|` node E-POSFIX):
`E T(0,z) − μ(z) ≍ sd T(0,z)` for every nonzero lattice vector, both positive. -/
theorem meanExcess_asymp_sd_passageTime_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU :
UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : Vertex 1, z ≠ 0 →
      Integrable (fun ω => (passageTime ω 0 z : ℝ) ^ 2) P ∧
      0 < variance (fun ω => (passageTime ω 0 z : ℝ)) P ∧
      c * Real.sqrt (variance (fun ω => (passageTime ω 0 z : ℝ)) P) ≤
        (∫ ω, (passageTime ω 0 z : ℝ) ∂P) - μ.val (point z) ∧
      (∫ ω, (passageTime ω 0 z : ℝ) ∂P) - μ.val (point z) ≤
        C * Real.sqrt (variance (fun ω => (passageTime ω 0 z : ℝ)) P) := by
  exact @meanExcess_asymp_sd_passageTime_of_useful_of_inputs
    @flat_mean_variance_moments_of_useful
    @evariance_passageTime_scaleR_bounds
    @envelopeB_le_mul_scaleR
    @scaleR_growth
    F _ hU P _ hP μ hμ

end FPPCurvature
