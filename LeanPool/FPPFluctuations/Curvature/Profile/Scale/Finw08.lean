/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Ratio
import LeanPool.FPPFluctuations.Curvature.Profile.Double.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Shrink
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Bounds
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Lipschitz
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Jensen

/-! Unconditional exports for CE-SCALE. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- d:scale: d:both, d:power, d:ratio (pl:2302–2309). -/
theorem tangent_secondDiff_scaleR_powers_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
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
          scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t) := by
  exact @tangent_secondDiff_scaleR_powers_of_useful_of_inputs
    @slopeCost_deriv_adjacent_doubling_of_useful
    @scaleR_growth
    F _ hU P _ hP μ hμ

/-- g:shrink (pl:2438–2440). -/
theorem scaleU_shrink_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ ρ₁ s₀ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ 1 ≤ s₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s s' : ℝ, s₀ ≤ s →
      2 * s ≤ s' → scaleU μ s' t ≤ ρ₁ * scaleU μ s t := by
  exact @scaleU_shrink_of_useful_of_inputs
    @slopeCost_deriv_adjacent_doubling_of_useful
    F _ hU P _ hP μ hμ

/-- g:power and g:upper (pl:2442–2446). -/
theorem profileE_profileK_bounds_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
        (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀ →
          c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧
          profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s t) ∧
        (∀ y : ℝ, 0 ≤ profileK μ t s y ∧
          profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ * scaleR μ s t) := by
  exact @profileE_profileK_bounds_of_useful_of_inputs
    @slopeCost_deriv_adjacent_doubling_of_useful
    F _ hU P _ hP μ hμ

/-- g:lip (pl:2446–2450). -/
theorem profileK_lipschitz_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s B : ℝ, 1 ≤ s → 1 ≤ B →
      B * scaleU μ s t ≤ c₀ → ∀ a : ℝ, 0 < a → a < 1 / 10 → ∀ l y l' y' : ℝ,
      s / 2 ≤ l → l ≤ 5 * s → |y| ≤ C₀ * B * scaleW μ s t →
      |l' - l| ≤ a * s → |y' - y| ≤ a * B * scaleW μ s t →
      |profileK μ t l' y' - profileK μ t l y| ≤ C * a * profileE μ t s B := by
  exact @profileK_lipschitz_of_useful_of_inputs
    @slopeCost_deriv_adjacent_doubling_of_useful
    F _ hU P _ hP μ hμ C₀ hC₀

/-- g:jensen (pl:2553–2558), deterministic: consecutive chord slopes `a₁, a₂` over lengths
`l, l' − l` with `2 l ≤ l' ≤ 4 l`. -/
theorem slopeCost_jensen_gap_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (δ C₀ : ℝ) (hδ : 0 < δ) (hC₀ : 1 ≤ C₀) :
    ∃ c₁ c₀ : ℝ, 0 < c₁ ∧ 0 < c₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l l' b a₁ a₂ : ℝ, 1 ≤ l →
      2 * l ≤ l' → l' ≤ 4 * l → 1 ≤ b → b * scaleU μ l t ≤ c₀ →
      δ * b * scaleU μ l t ≤ |a₁ - a₂| → |a₁ - t| ≤ C₀ * b * scaleU μ l t →
      |a₂ - t| ≤ C₀ * b * scaleU μ l t →
      c₁ * profileE μ t l b ≤
        l * slopeCost μ a₁ + (l' - l) * slopeCost μ a₂ -
          l' * slopeCost μ ((l * a₁ + (l' - l) * a₂) / l') := by
  exact @slopeCost_jensen_gap_of_useful_of_inputs
    @slopeCost_deriv_adjacent_doubling_of_useful
    F _ hU P _ hP μ hμ δ C₀ hδ hC₀

end FPPCurvature
