/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic

/-! Usefulness, strict convexity, and passage-time tails in the forms used by the INT engine. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Strict convexity of the time-constant unit ball from the planar shape theorem. -/
theorem strictConvex_timeConstant_input_of_useful_of_inputs
    (h_strictConvex_timeConstant_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1} := by
  exact h_strictConvex_timeConstant_of_useful F hU P hP μ hμ

/-- The weight-law assumptions required by the INT engine follow from usefulness. -/
theorem assumptionW_input_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F) : AssumptionW 1 F := by
  exact hU.assumptionW

/-- The planar tail bound on the INT slope window, with rounded endpoints. -/
theorem measure_abs_passageTime_round_sub_gt_le_envelopeB_input_of_useful_of_inputs
    (h_measure_abs_passageTime_round_sub_gt_le_envelopeB :
      ∀ (F : Measure ℝ≥0)
        [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure
          P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
        (_hρ' : ρ < 1 / 2) (K : ℝ),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 1 ≤ x →
          P {ω | C * x ^ 2 * envelopeB μ ρ 1 n t <
              |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 1 ≤ x →
      P {ω | C * x ^ 2 * envelopeB μ ρ 1 n t <
          |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
        ENNReal.ofReal (Real.exp (-x)) := by
  exact h_measure_abs_passageTime_round_sub_gt_le_envelopeB F hU P hP μ hμ ρ hρ hρ' 2

/-- The planar tail bound on the INT slope window, with integer endpoints. -/
theorem measure_abs_passageTime_sub_gt_le_envelopeB_input_of_useful_of_inputs
    (h_measure_abs_passageTime_sub_gt_le_envelopeB :
      ∀ (F : Measure ℝ≥0)
        [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure
          P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
        (_hρ' : ρ < 1 / 2) (K : ℝ),
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ K * n → ∀ x : ℝ, 1 ≤ x →
          P {ω | C * x ^ 2 * envelopeB μ ρ 1 n ((y : ℝ) / n) <
              |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x →
      P {ω | C * x ^ 2 * envelopeB μ ρ 1 n ((y : ℝ) / n) <
          |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
        ENNReal.ofReal (Real.exp (-x)) := by
  exact h_measure_abs_passageTime_sub_gt_le_envelopeB F hU P hP μ hμ ρ hρ hρ' 2

end FPPCurvature
