/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Order.SuccPred.Int
import Mathlib.LinearAlgebra.Matrix.Rank
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Percolation.Weights.Levels
import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.Percolation.HalfLeBondCriticalProb
import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Companions.BondCriticalProbPos

/-! Implications between usefulness and the weight-law assumptions used in planar FPP. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem found_half_le_ofReal {p : ℝ} (hp : 1 / 2 ≤ p) :
    (1 / 2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
  have h := ENNReal.ofReal_le_ofReal hp
  rwa [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat] at h

theorem UsefulLaw.assumptionW {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hU : UsefulLaw F) :
    AssumptionW 1 F := by
  refine ⟨hU.exp_moment, ?_⟩
  by_cases hmin : minWeight F = 0
  · exact (hU.atom_zero hmin).trans_le
      (found_half_le_ofReal AhlbergHoffman.Strict.half_le_bondCriticalProb)
  · have hpos : (0 : ℝ≥0) < minWeight F := pos_iff_ne_zero.mpr hmin
    have hzero : F {0} = 0 :=
      measure_mono_null (singleton_subset_iff.mpr hpos)
        (AhlbergHoffman.Strict.Percolation.measure_Iio_weightEssInf F)
    rw [hzero]
    exact ENNReal.ofReal_pos.mpr (CurvatureVariance.bondCriticalProb_pos le_rfl)

theorem UsefulLaw.of_atom_lt_half_of_inputs {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hhalf : (1 / 2 : ℝ) ≤ orientedCriticalProb)
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) : UsefulLaw F := by
  refine ⟨hexp, ?_, fun _ => hatom.trans_le (found_half_le_ofReal hhalf)⟩
  intro hmin
  simpa only [hmin] using hatom

end FPPCurvature
