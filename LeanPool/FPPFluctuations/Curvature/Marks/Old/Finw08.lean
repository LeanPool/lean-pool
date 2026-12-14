/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Marks.Old.Probability
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.AllWalk.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Freq.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Ends.Finw08

/-! The probability bound for the original-weight channel tests. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory
open scoped NNReal ENNReal

/-- CM-OLD (pl:4469–4482): the original-weight tests fail with probability at most `η` for a fixed
power `PK = (log K)^{A}` of `log K`, all large `K` and `k ≥ k₀(K)`. -/
theorem channelOldTests_fail_le (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) :
    ∃ c₁ A : ℝ, 0 < c₁ ∧ 1 ≤ A ∧ ∀ D D₁ η : ℝ, 2 ≤ D → 1 ≤ D₁ → 0 < η →
      ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ r ∈ markRadii h₀ k, ∀ α : ℝ, (α = 1 ∨ α = 1 / 2) →
      ∀ (i₀ : ℤ) (ℓ : ℕ), ((ℓ : ℝ) * (k ^ 19 : ℕ) = α * r) → K ∣ ℓ → ∀ y₀ : ℤ,
        P {ω | ¬ ChannelOldTests μ t (k ^ 19) i₀ ℓ y₀ K D c₁ (Real.log K ^ A)
          (scaleW μ (shortLen (k ^ 19) ℓ K) t) (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t)
          (scaleR μ (shortLen (k ^ 19) ℓ K) t)
          (fun m => scaleR μ (m * shortLen (k ^ 19) ℓ K) t) (scaleW μ r t) ω} ≤
          ENNReal.ofReal η := by
  exact @channelOldTests_fail_le_of_inputs
    @scaleR_growth
    @allwalk_reducedCost_lower_of_useful
    @intervalZ_tail_and_freq
    @layerEnds_holdsWOP
    F _ hU P _ hP μ hμ h₀ hh₀ hh₀'

end FPPCurvature
