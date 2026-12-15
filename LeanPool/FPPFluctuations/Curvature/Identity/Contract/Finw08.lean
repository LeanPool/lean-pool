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
import LeanPool.FPPFluctuations.Curvature.Identity.Contract.Contraction
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Finw08

/-! Unconditional exports for CG-CONTRACT. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- (CG-CONTRACT) **l:jensen** (pl:3664–3676). -/
theorem profileK_contract
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ ∀ ρ₂ : ℝ, ρ₁ < ρ₂ → ρ₂ < 1 → ∃ u₀ c₄ l₀ : ℝ,
      0 < u₀ ∧ 0 < c₄ ∧ 0 < l₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l : ℝ, l₀ ≤ l → ∀ w₁ w₂ : ℝ,
        |w₁| ≤ u₀ * l → |w₂| ≤ u₀ * l → 1 ≤ |w₁| / scaleW μ l t →
        ρ₂ * (|w₁ + w₂| / scaleW μ (2 * l) t) ≤ |w₁| / scaleW μ l t →
          c₄ * profileE μ t l (|w₁| / scaleW μ l t) ≤
            profileK μ t l w₁ + profileK μ t l w₂ - profileK μ t (2 * l) (w₁ + w₂) := by
  exact @profileK_contract_of_inputs
    @slopeCost_jensen_gap_of_useful
    @scaleU_shrink_of_useful
    F _ hU P _ hP μ hμ

/-- (CG-CONTRACT) **l:iterate** (pl:3678–3682), as an inequality between numbers. -/
theorem displacement_iterate
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ ∀ ρ₂ : ℝ, ρ₁ < ρ₂ → ρ₂ < 1 → ∃ u₀ ε₂ : ℝ, 0 < u₀ ∧ 0 < ε₂ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₂ → ∃ C l₀ : ℝ, 0 < C ∧ 0 < l₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l : ℝ, l₀ ≤ l → ∀ w₁ w₂ A₁ A₂ E₁ E₂ E₃ b : ℝ,
        0 ≤ E₁ → 0 ≤ E₂ → 0 ≤ E₃ → 0 ≤ b → |w₁| ≤ u₀ * l → |w₂| ≤ u₀ * l →
        (1 - ε) * profileK μ t l w₁ - E₁ ≤ A₁ → (1 - ε) * profileK μ t l w₂ - E₂ ≤ A₂ →
        A₁ + A₂ ≤ (1 + ε) * profileK μ t (2 * l) (w₁ + w₂) + E₃ + b →
          |w₁| / scaleW μ l t ≤ ρ₂ * (|w₁ + w₂| / scaleW μ (2 * l) t) +
            C * (1 + (b + E₁ + E₂ + E₃) / scaleR μ l t) := by
  exact @displacement_iterate_of_inputs
    @slopeCost_jensen_gap_of_useful
    @scaleU_shrink_of_useful
    @profileE_profileK_bounds_of_useful
    @tangent_secondDiff_scaleR_powers_of_useful
    F _ hU P _ hP μ hμ

end FPPCurvature
