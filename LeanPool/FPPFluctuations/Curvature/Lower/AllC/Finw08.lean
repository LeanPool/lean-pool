/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Contact.Defs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SecondDiff
public import LeanPool.FPPFluctuations.Lattice.PowRate.Events
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Lower.AllC.Useful
import LeanPool.FPPFluctuations.Curvature.Upper.Smooth.Useful
import LeanPool.FPPFluctuations.Curvature.Lower.Angle.Finw08

/-! Unconditional exports for CC-ALLC. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- `f:allC`, first assertion: `R_K` for every `K` (pl:1780–1795). -/
theorem rateFlat_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 0 < K) :
    RateFlat P μ K := by
  exact @rateFlat_of_useful_of_inputs
    @secondDiff_le_rpow_and_isC1HolderOnCircle
    @direction_le_log_of_useful
    F _ hU P _ hP μ hμ K hK

/-- `f:allC`, second assertion: `cts_a` for every `a > 0` (pl:1780–1782, pl:1795). -/
theorem contactBound_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (a : ℝ) (ha : 0 < a) :
    ContactBound P μ a := by
  exact @contactBound_of_useful_of_inputs
    @secondDiff_le_rpow_and_isC1HolderOnCircle
    @direction_le_log_of_useful
    F _ hU P _ hP μ hμ a ha

end FPPCurvature
