/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Layers
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.ScaleR
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Curvature.Identity.One.Price
import LeanPool.FPPFluctuations.Curvature.Brownian.Repair.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.One.Interval
import LeanPool.FPPFluctuations.Curvature.Profile.AllWalk.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Finw08

/-! Unconditional exports for CG-ONE. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- (CG-ONE) **l:price** (pl:3579–3582): per cut pair at time distance `s ≤ 16 N_*` and transverse
offset `|P(y − x)| ≤ s/4` (all pairs of (l:up), since `u_* ≤ 1/4`), the layered time exceeds the
passage time by `v Q_s` with probability `≤ C e^{−c (n + v)^ω}`. -/
theorem layeredTime_sub_passageTime_tail
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C c ω₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ω₀ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ i j : ℤ, i < j → (((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19) ≤ 16 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100
      : ℝ)) →
      ∀ y w : ℤ, |((w - y : ℤ) : ℝ) - t * (((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19)| ≤
          (((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19) / 4 →
      ∀ v : ℝ, 1 ≤ v →
        P {ω | ENNReal.ofReal ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ) +
            v * scaleR μ (((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19) t) <
          layeredTime (k ^ 19) i j ω y w} ≤
        ENNReal.ofReal (C * Real.exp (-(c * ((k : ℝ) ^ 20 + v) ^ ω₀))) := by
  exact @layeredTime_sub_passageTime_tail_of_inputs
    @layeredTime_sub_passageTime_le_of_useful
    @scaleR_growth
    F _ hU P _ hP μ hμ

/-- (CG-ONE) **Lemma l:one** alone (pl:3571–3590). -/
theorem intervalZ_tail
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
      ∃ C c κ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
        ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → ∀
        h : ℝ,
          Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε) ∧
          (∀ ω ω' : Config 1, (∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i < b ∧ InLayer ((k ^ 19)) i e) →
              ω e = ω' e) →
            intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω =
              intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω') ∧
          ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω}
          ≤
            ENNReal.ofReal (C * Real.exp (-c * s ^ κ)) := by
  exact @intervalZ_tail_of_inputs
    @layeredTime_sub_passageTime_le_of_useful
    @scaleR_growth
    @allwalk_reducedCost_lower_of_useful
    @profile_cost_window_of_useful
    F _ hU P _ hP μ hμ

end FPPCurvature
