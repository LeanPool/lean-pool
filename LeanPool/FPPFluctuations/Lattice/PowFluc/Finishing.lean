/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowDeduce
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Lattice.PowFluc
import LeanPool.FPPFluctuations.Lattice.PowShape.Finishing
import LeanPool.FPPFluctuations.Lattice.ScMain.Finishing

/-! Unconditional exports for POW-FLUC. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

theorem pow_fluctuations_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ p c C : ℝ, 2 ≤ p ∧ 0 < c ∧ 0 < C ∧
      (∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, |u| ≤ 1 →
        c * |u| ^ p ≤ slopeCost μ (t + u) - slopeCost μ t - deriv (slopeCost μ) t * u) ∧
      (∀ z : Vertex 1, z ≠ 0 →
        (∀ x : ℝ, 1 ≤ x →
          P {ω | C * x ^ 2 * ‖point z‖ ^ ((1 : ℝ) / 2 - 1 / (4 * p - 2)) <
              |(passageTime ω 0 z : ℝ) - μ.val (point z)|} ≤ ENNReal.ofReal (Real.exp (-x))) ∧
        evariance (fun ω => (passageTime ω 0 z : ℝ)) P ≤
          ENNReal.ofReal ((C * ‖point z‖ ^ ((1 : ℝ) / 2 - 1 / (4 * p - 2))) ^ 2) ∧
        (∫ ω, (passageTime ω 0 z : ℝ) ∂P) - μ.val (point z) ≤
          C * ‖point z‖ ^ ((1 : ℝ) / 2 - 1 / (4 * p - 2))) := by
  exact pow_fluctuations_of_atom_lt_half_of_inputs @pow_shape_of_atom_lt_half
    @measure_abs_passageTime_sub_gt_le_envelopeB_of_atom_lt_half F hexp hatom P hP μ hμ

theorem pow_scaleR_le_rpow_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
        scaleR μ s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ) := by
  exact pow_scaleR_le_rpow_of_atom_lt_half_of_inputs @pow_shape_of_atom_lt_half F hexp hatom P hP μ
    hμ

theorem pow_scaleB_le_rpow_of_atom_lt_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ r : ℝ, 1 ≤ r →
        envelopeB μ (1 / 10) 1 r t ≤ C * r ^ ((1 : ℝ) / 2 - ξ) := by
  exact pow_scaleB_le_rpow_of_atom_lt_half_of_inputs @pow_shape_of_atom_lt_half F hexp hatom P hP μ
    hμ

end FPPLattice
