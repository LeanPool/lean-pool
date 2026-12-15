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
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
import LeanPool.FPPFluctuations.Curvature.Approach.Trial.Finw08
import LeanPool.FPPFluctuations.Curvature.Marks.Price.BoxLow
import LeanPool.FPPFluctuations.Curvature.Marks.Price.Strength
import LeanPool.FPPFluctuations.Curvature.Profile.AllWalk.Finw08

/-! Unconditional exports for CM-PRICE. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- CM-PRICE (v:price, pl:4483–4488; AUD-P3 P16): for strength `H ≥ 1` the number `J` of pieces
of the middle quarter is a power of two fixed by `H` (the first power of two above `C₃H²`), and the
interval length `ℓ` (in layers) is divisible by `4JK`, so every piece is a whole number of layers.
The strength event then has probability at least `exp(−C₂ H²)`, for box radius `D₁ W_s`,
`D₁ ≥ D₁min`. -/
theorem strengthEvent_prob_ge (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) :
    ∃ C₂ D₁min : ℝ, 0 < C₂ ∧ 1 ≤ D₁min ∧ ∀ D₁ H : ℝ, D₁min ≤ D₁ → 1 ≤ H →
      ∃ J : ℕ, 1 ≤ J ∧ (∃ a : ℕ, J = 2 ^ a) ∧
      ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k,
      ∀ (i₀ : ℤ) (ℓ K j : ℕ) (y₀ g : ℤ), 1 ≤ K → 4 * J * K ∣ ℓ → (ℓ : ℝ) * (k ^ 19 : ℕ) ≤ r →
      j < K → ((ℓ / K * k ^ 19 : ℕ) : ℝ) ≥ (r : ℝ) / (2 * K) →
        ENNReal.ofReal (Real.exp (-(C₂ * H ^ 2))) ≤
          P (strengthEvent μ t (k ^ 19) i₀ y₀ ℓ K j g (scaleW μ (shortLen (k ^ 19) ℓ K) t)
            (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t) (H * scaleR μ (shortLen (k ^ 19) ℓ K) t)) :=
            by
  exact @strengthEvent_prob_ge_of_inputs
    @layered_trial_of_useful
    F _ hU P _ hP μ hμ h₀ hh₀ hh₀'

/-- CM-PRICE (v:boxlow before conditioning, pl:4492–4493): failure probability `≤ C e^{−c₃ B}`. -/
theorem boxLow_fail_le (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (D₁ : ℝ) (hD₁ : 1 ≤ D₁) :
    ∃ C c₃ : ℝ, 0 < C ∧ 0 < c₃ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ r ∈ markRadii h₀ k, ∀ (i₀ : ℤ) (ℓ K j : ℕ) (y₀ g : ℤ), 2 ^ 8 * K ∣ ℓ →
      (ℓ : ℝ) * (k ^ 19 : ℕ) ≤ r → j < K → ((ℓ / K * k ^ 19 : ℕ) : ℝ) ≥ (r : ℝ) / (2 * K) →
      ∀ B : ℝ, 1 ≤ B →
        P {ω | ¬ BoxLow μ t (k ^ 19) i₀ y₀ ℓ K j g (scaleW μ (shortLen (k ^ 19) ℓ K) t)
          (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t) (B * scaleR μ (shortLen (k ^ 19) ℓ K) t) ω} ≤
          ENNReal.ofReal (C * Real.exp (-(c₃ * B))) := by
  exact @boxLow_fail_le_of_inputs
    @allwalk_reducedCost_lower_of_useful
    F _ hU P _ hP μ hμ h₀ hh₀ hh₀' D₁ hD₁

end FPPCurvature
