/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Move.Condition
public import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Brownian.Gauss.Main
import LeanPool.FPPFluctuations.Curvature.Brownian.Move.Finw12

/-! Unconditional minima gauss compare of useful. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- h:gauss, h:minima (pl:3100–3104): finitely many well-separated sites, both profiles. -/
theorem minima_gauss_compare_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ ζ a₀ C : ℝ, 0 < ζ ∧ ζ < 1 / 100 ∧ 0 < a₀ ∧ a₀ ≤ 1 / 200 ∧ 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ C ∧
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ (j : ℕ) [NeZero j], (j : ℝ) ≤ ((k : ℝ) ^ 20) ^ (a₀ / 20) →
      ∀ y : Fin j → ℤ,
      (∀ l, |(y l : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (a₀ / 20) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ l l' : Fin j, l < l' →
        ((k : ℝ) ^ 20) ^ (-a₀) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y l' : ℝ) - y l) →
      ∀ u : Fin j → ℝ, ∀ G : Config 1 → ℤ → ℝ,
      (G = fun ω y' => (layeredProfile (k ^ 19) m (respTilt μ k t x) ω y').toReal) ∨
        (G = fun ω y' => (corLinearExit 0 ((m * k ^ 19 : ℕ) : ℤ) (respTilt μ k t x) y' ω).toReal) →
      Integrable (fun ω => ⨅ l : Fin j, (u l + G ω (y l) - G ω 0)) P ∧
      |(∫ ω, ⨅ l : Fin j, (u l + G ω (y l) - G ω 0) ∂P) -
        ∫ ξ, ⨅ l : Fin j, (u l + gridWalk ξ (y l))
          ∂gaussIncrLaw (GridEdge ⌈((k : ℝ) ^ 20) ^ (a₀ / 20) * scaleW μ ((k : ℝ) ^ 20) t⌉₊)
            (Real.toNNReal (2 * κ))| ≤
        C * ((k : ℝ) ^ 20) ^ (-(a₀ / 20)) * scaleR μ ((k : ℝ) ^ 20) t := by
  exact minima_gauss_compare_of_useful_of_inputs noisyMin_one_move_of_useful F hU P hP μ hμ

end FPPCurvature
