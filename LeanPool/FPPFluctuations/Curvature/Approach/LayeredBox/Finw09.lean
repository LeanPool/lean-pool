/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.LayeredBox.Cuts
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Stability.Box.Defs
public import LeanPool.FPPFluctuations.Curvature.Stability.Control.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.LayeredBox.Main
import LeanPool.FPPFluctuations.Curvature.Approach.Trial.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Freq.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Stability.Control.Finw08

/-! Unconditional exports for CK-LBOX. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- a:box for layered crossings between cuts (pl:4117 "In Lemma a:box round subdivisions to cuts.
Use Proposition l:compact for end connections bounded in cost and range, and e:trial in the
middle. These decreasing events still have probabilities bounded below."): for every `B ≥ 0` there
are `L₀ > B + 3`, `p_* > 0` such that for large `k`, boxes of `q' ≥` layers between cuts of length
between `l/2` and `3l`, `q₀ L ≤ l ≤ N_*`, have the layered box event with probability `≥ p_*`. -/
theorem layeredBoxEvent_prob_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ B : ℝ, 0 ≤ B → ∃ L₀ pstar : ℝ, B + 3 < L₀ ∧ 0 < pstar ∧ ∃ q₀ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l : ℕ, q₀ * k ^ 19 ≤ l →
      (l : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ q' : ℕ, l ≤ 2 * (q' * k ^ 19) → q' * k ^ 19 ≤ 3 * l → ∀ (κ : ℤ) (h' : ℝ),
      ENNReal.ofReal pstar ≤
        P (boxEvent μ t h' (IsCutCrossing (k ^ 19)) B L₀ l (κ * ((k ^ 19 : ℕ) : ℤ))
          (q' * k ^ 19)) := by
  exact @layeredBoxEvent_prob_of_useful_of_inputs
    @scaleR_growth
    @scaleW_ratio_of_useful
    @visitControl_of_useful
    @intervalZ_tail_and_freq
    @compact_and_short_of_shellZ_le
    @layered_trial_of_useful
    F _ hU P _ hP μ hμ

end FPPCurvature
