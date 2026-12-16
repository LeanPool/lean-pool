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
public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.Cylinder.Finw11
import LeanPool.FPPFluctuations.Curvature.Approach.Project.Probability

/-! Conditional crossing failure for useful laws. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

/-- (o:prob) (pl:4199–4203): given `M₀` and `ξ > 0`, for small `σ`, `P(B_z | ℋ_z) ≤ ξ` at every
cylinder of a radius of `𝒟` far from the ends, for large `n`. -/
theorem condOutside_crossingFail_le_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (lam₁ lam₂ : ℝ) (hlam₁ : 0 < lam₁)
    (hlam₁₂ : lam₁ < lam₂) (hlam₂ : lam₂ < 1 / 20) (T₀ : ℕ) (hT₀ : 4 ≤ T₀) (τ D : ℝ)
    (hτ : 0 < τ) (hτ' : τ < 1 / 4) (hD : 10 * ((T₀ : ℝ) + 2) < D) :
    ∀ M₀ : ℝ, 0 < M₀ → ∀ ξ : ℝ, 0 < ξ → ∃ σ₀ : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ (f g : Fin 2 → ℤ → EReal) (j : ℕ),
      ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₂) ≤ ((2 ^ j * k ^ 19 : ℕ) : ℝ) →
      ((2 ^ j * k ^ 19 : ℕ) : ℝ) ≤ ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁) →
      ∀ (κ y : ℤ) (ω : Config 1), i₀ + 3 * (T₀ + 2) * 2 ^ j ≤ κ → κ + 3 * (T₀ + 2) * 2 ^ j ≤ i₁ →
      (∀ J, ∀ᵐ ξ' ∂Measure.infinitePi (fun _ : Edge 1 => F),
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
            (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D κ y) ω ξ') ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
            (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D κ y) ω ξ') ≠ ⊥) →
      condOutside (fun _ : Edge 1 => F) (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D κ y)
        (crossingFailSet μ t (k ^ 19) i₀ i₁ f g (2 ^ j) (T₀ + 2) T₀ D σ M₀ τ κ y) ω ≤
        ENNReal.ofReal ξ := by
  exact condOutside_crossingFail_le_of_useful_of_inputs
    (h_cylinderTight_of_useful := @cylinderTight_of_useful)
    F hU P hP μ hμ lam₁ lam₂ hlam₁ hlam₁₂ hlam₂ T₀ hT₀ τ D hτ hτ' hD

end FPPCurvature
