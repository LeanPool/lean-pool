/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs

/-! Upper power bounds for the envelope and fluctuation scale used by the INT engine. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The upper power bound for the envelope with the exponent gap capped at one sixth. -/
theorem pow_scaleB_le_rpow_input_of_useful_of_inputs
    (h_scaleR_envelopeB_rough_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ) (_hT : 1 ≤ T),
        ∃ ξ c C : ℝ, 0 < ξ ∧ ξ < 1 / 2 ∧ 0 < c ∧ 0 < C ∧ ∀ s : ℝ, 1 ≤ s → ∀ t : ℝ, |t| ≤ T →
          c * s ^ ((1 : ℝ) / 6) ≤ scaleR μ s t ∧
          scaleR μ s t ≤ envelopeB μ (1 / 10) 1 s t ∧
          envelopeB μ (1 / 10) 1 s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ r : ℝ, 1 ≤ r →
        envelopeB μ (1 / 10) 1 r t ≤ C * r ^ ((1 : ℝ) / 2 - ξ) := by
  obtain ⟨ξ, _, C, hξ, _, _, hC, hbound⟩ :=
    h_scaleR_envelopeB_rough_of_useful F hU P hP μ hμ 1 le_rfl
  refine ⟨C, min ξ (1 / 6), hC, lt_min hξ (by norm_num), min_le_right _ _, ?_⟩
  intro t ht s hs
  obtain ⟨_, _, hb⟩ := hbound s hs t ht
  exact hb.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hs
      (sub_le_sub_left (min_le_left ξ (1 / 6)) _)) hC.le)

/-- The upper power bound for the fluctuation scale with the exponent gap capped at one sixth. -/
theorem pow_scaleR_le_rpow_input_of_useful_of_inputs
    (h_scaleR_envelopeB_rough_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ) (_hT : 1 ≤ T),
        ∃ ξ c C : ℝ, 0 < ξ ∧ ξ < 1 / 2 ∧ 0 < c ∧ 0 < C ∧ ∀ s : ℝ, 1 ≤ s → ∀ t : ℝ, |t| ≤ T →
          c * s ^ ((1 : ℝ) / 6) ≤ scaleR μ s t ∧
          scaleR μ s t ≤ envelopeB μ (1 / 10) 1 s t ∧
          envelopeB μ (1 / 10) 1 s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
        scaleR μ s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ) := by
  obtain ⟨ξ, _, C, hξ, _, _, hC, hbound⟩ :=
    h_scaleR_envelopeB_rough_of_useful F hU P hP μ hμ 1 le_rfl
  refine ⟨C, min ξ (1 / 6), hC, lt_min hξ (by norm_num), min_le_right _ _, ?_⟩
  intro t ht s hs
  obtain ⟨_, hr, hb⟩ := hbound s hs t ht
  exact (hr.trans hb).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hs
      (sub_le_sub_left (min_le_left ξ (1 / 6)) _)) hC.le)

end FPPCurvature
