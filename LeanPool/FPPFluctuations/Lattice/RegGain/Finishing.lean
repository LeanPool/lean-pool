/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegGain.HeavyBox
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPool.FPPFluctuations.Lattice.RegGain
import LeanPool.FPPFluctuations.Lattice.IntMainFinalFin
import LeanPool.FPPFluctuations.Lattice.RegCollision.Finishing
import LeanPool.FPPFluctuations.Lattice.RegDirection.Finishing

/-! # Heavy boxes and improved growth of the intrinsic scale -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

theorem reg_measure_heavy_box_failure_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ (v : ℝ≥0) (D : ℕ) (c : ℝ), minWeight F < v ∧ 1 ≤ D ∧ 0 < c ∧
      ∀ p : ℝ, 0 < p → ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, 6 ≤ N ∧
        ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, N ≤ n →
          let b := regVarianceWidth D n
          P {ω | ∃ (w : (latticeGraph 1).Walk 0 (regTarget n t)),
            w.IsPath ∧ walkCost ω w = passageTime ω 0 (regTarget n t) ∧
            ∃ i ∈ regMiddle n, ∃ y : ℤ, regFirstHit i w = some (vtx i y) ∧
              (regHeavyIn v i y b ω w : ℝ) < c * b} ≤ ENNReal.ofReal (A * (n : ℝ) ^ (-p)) := by
  exact reg_measure_heavy_box_failure_le_of_inputs
    @reg_measure_geodesic_direction_failure_le F hexp hatom P hP μ hμ

/-- REG-9, the improved growth of the intrinsic scale. -/
theorem exists_reg_scaleR_gt_quarter_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ β c : ℝ, (1 / 4 : ℝ) < β ∧ β < 1 / 3 ∧ 0 < c ∧
      ∀ (t : ℝ), |t| ≤ 1 → ∀ (s : ℝ), 1 ≤ s → c * s ^ β ≤ scaleR μ s t := by
  exact exists_reg_scaleR_gt_quarter_of_atom_lt_half_of_inputs
    @reg_measure_geodesic_direction_failure_le
    @exists_reg_truncated_collision_of_atom_lt_half
    @int_passageTime_scaleR_bounds_of_atom_lt_half F hexp hatom P hP μ hμ

end FPPLattice
