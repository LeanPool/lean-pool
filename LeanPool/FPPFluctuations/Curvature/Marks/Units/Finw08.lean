/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
import LeanPool.FPPFluctuations.Curvature.Marks.Units.Bounds
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Finw08

/-! Unconditional exports for CM-UNITS. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- CM-UNITS (v:rat, pl:4457–4460). -/
theorem channel_units
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ K : ℕ, (∃ a : ℕ, K = 2 ^ a) → ∀ b : ℕ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k, ∀ α : ℝ, (α = 1 ∨ α = 1 / 2) →
      ∀ ℓ : ℕ, ((ℓ : ℝ) * (k ^ 19 : ℕ) = α * r) →
        2 ^ b * K ∣ ℓ ∧
        ((shortLen (k ^ 19) ℓ K : ℕ) : ℝ) * K = α * r ∧
        scaleR μ (shortLen (k ^ 19) ℓ K) t / scaleR μ r t ≤ C * (K : ℝ) ^ (-ρ) ∧
        Real.sqrt (α * K) ≤ K * scaleR μ (shortLen (k ^ 19) ℓ K) t / scaleR μ r t := by
  exact @channel_units_of_inputs
    @scaleR_growth
    F _ hU P _ hP μ hμ h₀ hh₀ hh₀'

/-- CM-UNITS (m:units, pl:4240–4245), for the tilt slope `t' = t_q` characterized by
`g'(t') = q` (unique by PL-F2 `respTilt_slope_scales_of_useful`). -/
theorem marks_units
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ζ : ℝ) (hζ : 0 < ζ) (_hζ' : ζ < 1 / 100) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ tq : ℝ, deriv (slopeCost μ) tq = respTilt μ k t x →
        scaleR μ ((k : ℝ) ^ 19) t / scaleR μ ((k : ℝ) ^ 20) t ≤
          C * ((k : ℝ) ^ 20) ^ (-(1 / 200 : ℝ)) ∧
        (respShift μ k t : ℝ) / scaleW μ ((k : ℝ) ^ 20) t ≤
          C * ((k : ℝ) ^ 20) ^ (-(1 / 100 : ℝ)) ∧
        c * ((k : ℝ) ^ 20) ^ (ζ / 10) * scaleR μ ((k : ℝ) ^ 20) t ≤
          scaleR μ ((m * k ^ 19 : ℕ) : ℝ) tq ∧
        scaleR μ ((m * k ^ 19 : ℕ) : ℝ) tq ≤
          C * ((k : ℝ) ^ 20) ^ (ζ / 2) * scaleR μ ((k : ℝ) ^ 20) t ∧
        |respTilt μ k t x - deriv (slopeCost μ) t| * respShift μ k t ≤
          C * scaleR μ ((k : ℝ) ^ 19) t := by
  exact @marks_units_of_inputs
    @scaleR_growth
    @respTilt_slope_scales_of_useful
    F _ hU P _ hP μ hμ ζ hζ _hζ'

end FPPCurvature
