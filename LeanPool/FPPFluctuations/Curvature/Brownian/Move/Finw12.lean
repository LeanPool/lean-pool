/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Move.Condition
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Brownian.Move.OneMove
import LeanPool.FPPFluctuations.Curvature.Brownian.Kappa.Finw12

/-! Unconditional noisyMin one move of useful. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- One move of h:gauss (h:move pl:3115–3119 and h:noise pl:3123–3126): shortening the interval
`l₀` by `d` (sites `≤ l₀` move up by `d`) while adding variance `2κd` to its noise changes the
noisy minimum by `O(d Q⁻¹ ε⁻² n^{−a₀} + d² (εQ)⁻³)`. Layered profile only (the ordinary profile
`F_{N,q}` is reached at the end of h:gauss, through h:join, pl:3138). -/
theorem noisyMin_one_move_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ ζ a₀ C : ℝ, 0 < ζ ∧ ζ < 1 / 100 ∧ 0 < a₀ ∧ a₀ ≤ 1 / 200 ∧ 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ C ∧
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ ε : ℝ, ((k : ℝ) ^ 20) ^ (-(3 * (a₀ / 20))) ≤ ε → ε ≤ 1 →
      ∀ (j : ℕ) [NeZero j], (j : ℝ) ≤ ((k : ℝ) ^ 20) ^ (a₀ / 20) →
      ∀ y : Fin j → ℤ, StrictMono y →
      (∀ l, |(y l : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (a₀ / 20) * scaleW μ ((k : ℝ) ^ 20) t) →
      ∀ (u : Fin j → ℝ) (v : Fin j → ℝ≥0),
      (∀ l, (ε * scaleR μ ((k : ℝ) ^ 20) t) ^ 2 ≤ (v l : ℝ)) →
      ∀ l₀ : Fin j, ∀ hl₀ : (l₀ : ℕ) + 1 < j,
      (((k : ℝ) ^ 20) ^ (-a₀) * scaleW μ ((k : ℝ) ^ 20) t + respShift μ k t ≤
        (y ⟨l₀ + 1, hl₀⟩ : ℝ) - y l₀) →
      let G := fun (ω : Config 1) (y' : ℤ) =>
        (layeredProfile (k ^ 19) m (respTilt μ k t x) ω y').toReal
      |noisyMin P G (fun l => if l ≤ l₀ then y l + respShift μ k t else y l) u
          (fun l => if l = l₀ then v l + Real.toNNReal (2 * κ * respShift μ k t) else v l) -
        noisyMin P G y u v| ≤
      C * ((respShift μ k t : ℝ) / scaleR μ ((k : ℝ) ^ 20) t * ε ^ (-(2 : ℝ)) *
          ((k : ℝ) ^ 20) ^ (-a₀) +
        (respShift μ k t : ℝ) ^ 2 * (ε * scaleR μ ((k : ℝ) ^ 20) t) ^ (-(3 : ℝ))) := by
  exact noisyMin_one_move_of_useful_of_inputs response_coeff_bounds_of_useful F hU P hP μ hμ

end FPPCurvature
