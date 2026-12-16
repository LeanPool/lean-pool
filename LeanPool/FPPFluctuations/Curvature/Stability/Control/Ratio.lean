/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The upper power bound for the squared fluctuation scale (pl:2798–2801). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

namespace FPPCurvature

theorem scaleW_ratio_of_useful_of_inputs
    (h_tangent_secondDiff_scaleR_powers_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ p₀ p₁ β₀ β₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 1 / 10 ≤ β₀ ∧ β₀ ≤ β₁ ∧ β₁ < 1 / 2 ∧
          0 < c ∧ 0 < C ∧ 0 < u₀ ∧
          ∀ t : ℝ, |t| ≤ 5 / 4 →
            (∀ u : ℝ, 0 < u → u ≤ u₀ →
              0 < secondDiff μ t u ∧
              c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) u ∧
              regTangent μ t (deriv (slopeCost μ) t) u ≤ C * secondDiff μ t u ∧
              c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) (-u) ∧
              regTangent μ t (deriv (slopeCost μ) t) (-u) ≤ C * secondDiff μ t u ∧
              c * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u))) ≤
                secondDiff μ t u ∧
              secondDiff μ t u ≤
                C * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u)))) ∧
            (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
              c * (v / u) ^ p₀ * secondDiff μ t u ≤ secondDiff μ t v ∧
              secondDiff μ t v ≤ C * (v / u) ^ p₁ * secondDiff μ t u) ∧
            (∀ r s : ℝ, 1 ≤ r → r ≤ s →
              c * (s / r) ^ β₀ * scaleR μ r t ≤ scaleR μ s t ∧
              scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ η C : ℝ, 0 < η ∧ η < 1 / 2 ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l s : ℝ, 1 ≤ l → l ≤ s →
      scaleW μ s t ≤ C * (s / l) ^ (1 - η) * scaleW μ l t := by
  obtain ⟨_, _, _, β, _, C, _, _, _, _, _, hβ, _, hC, _, hscale⟩ :=
    h_tangent_secondDiff_scaleR_powers_of_useful F hU P hP μ hμ
  let η : ℝ := min (1 - 2 * β) (1 / 4)
  refine ⟨η, C ^ 2, lt_min (by linarith) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), sq_pos_of_pos hC, ?_⟩
  intro t ht l s hl hls
  have hx : 1 ≤ s / l := (one_le_div (by linarith)).2 hls
  have hx₀ : 0 ≤ s / l := zero_le_one.trans hx
  have hη : η ≤ 1 - 2 * β := min_le_left _ _
  have hnonneg (r : ℝ) : 0 ≤ scaleR μ r t := by
    exact Real.sSup_nonneg fun _ hr => hr.1.le
  have h := pow_le_pow_left₀ (hnonneg s) ((hscale t ht).2.2 l s hl hls).2 2
  calc
    scaleW μ s t ≤ C ^ 2 * (s / l) ^ (β * 2) * scaleW μ l t := by
      rw [Real.rpow_mul hx₀, Real.rpow_two]
      simpa only [scaleW, mul_pow] using h
    _ ≤ C ^ 2 * (s / l) ^ (1 - η) * scaleW μ l t :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
          (sq_nonneg _)) (sq_nonneg _)

end FPPCurvature
