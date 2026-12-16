/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Lattice.RegPaths
import LeanPool.FPPFluctuations.Lattice.IntConnectFin
import LeanPool.FPPFluctuations.Lattice.RegDirection

/-! Unconditional exports for REG-DIRECTION. -/

public section

namespace FPPLattice

open CurvatureVariance Filter MeasureTheory ProbabilityTheory Set
open SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

theorem reg_measure_geodesic_direction_failure_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ K : ℝ, 0 < K ∧ ∃ D : ℕ, 1 ≤ D ∧
      ∀ ε : ℝ, 0 < ε → ∀ p : ℝ, 0 < p → ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, 6 ≤ N ∧
        ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, N ≤ n →
        P {ω | ∃ w : (latticeGraph 1).Walk 0 (regTarget n t),
          w.IsPath ∧ walkCost ω w = passageTime ω 0 (regTarget n t) ∧
          ((∃ x ∈ w.support, K * n < ‖point x‖) ∨
            ∃ j k : ℕ, j ≤ k ∧ k ≤ w.length ∧
              let z := point (w.getVert k) - point (w.getVert j)
              Real.log n ^ D ≤ ‖z‖ ∧
              ε < ‖‖z‖⁻¹ • z - ‖pt2 1 t‖⁻¹ • pt2 1 t‖)} ≤
          ENNReal.ofReal (A * (n : ℝ) ^ (-p)) := by
  exact reg_measure_geodesic_direction_failure_le_of_inputs
    @int_scaleR_growth_and_isC1HolderOnCircle F hexp hatom P hP μ hμ

end FPPLattice
