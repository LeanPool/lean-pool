/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Brownian.Kappa.Bounds
import LeanPool.FPPFluctuations.Curvature.Exchange.Resp.Finw12

/-! Unconditional response coeff bounds of useful. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- h:kappa (pl:3085–3098): any coefficient of (R) satisfies `−C n^{−a₀} ≤ κ ≤ C`,
`a₀ = min(a, θ, 1/200)`. -/
theorem response_coeff_bounds_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ ζ a θ C : ℝ, 0 < ζ ∧ ζ < 1 / 100 ∧ 0 < a ∧ 0 < θ ∧ 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → 1 ≤ respShift μ k t ∧ ∃ κ : ℝ,
      -(C * ((k : ℝ) ^ 20) ^ (-(min (min a θ) (1 / 200)))) ≤ κ ∧ κ ≤ C ∧
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ IA IB : Finset ℤ, IA.Nonempty → IB.Nonempty →
      (∀ y ∈ IA ∪ IB, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ a * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ IA, ∀ y' ∈ IB,
        ((k : ℝ) ^ 20) ^ (-a) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      ∀ fA fB : ℤ → ℝ, ∀ φ : ℝ → ℝ, (∀ c, |φ c| ≤ 1) → LipschitzWith 1 φ →
      |responseFunctional P (k ^ 19) m (respShift μ k t) (respTilt μ k t x)
          (scaleR μ ((k : ℝ) ^ 20) t) IA IB fA fB φ -
        κ * ∫ ω, φ ((groupValue (k ^ 19) m (respTilt μ k t x) IA fA 0 ω -
            groupValue (k ^ 19) m (respTilt μ k t x) IB fB 0 ω) /
              scaleR μ ((k : ℝ) ^ 20) t) ∂P| ≤
        C * ((k : ℝ) ^ 20) ^ (-θ) := by
  exact response_coeff_bounds_of_useful_of_inputs response_formula_of_useful F hU P hP μ hμ

end FPPCurvature
