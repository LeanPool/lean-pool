/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Algebra.Order.Round
import LeanPool.FPPFluctuations.Curvature.Approach.Trial.Main
import LeanPool.FPPFluctuations.Curvature.Profile.Compact.Finw08
import LeanPool.FPPFluctuations.Curvature.Brownian.Repair.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Freq.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08

/-! Unconditional exports for CK-TRIAL. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- e:trial (pl:3844–3848): for `L ≤ l = mL ≤ N_* = 4 n^{1.01}` (`n = k²⁰`, `L = k¹⁹`), with
probability at least `c₁` there is a layered crossing between given sites within one vertical unit
of a line of slope `t` with `A(π) ≤ −c₁ Q_l` and vertical distance at most `C₁ W_l`
from the line. -/
theorem layered_trial_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ m : ℕ, 1 ≤ m → ((m * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ (κ : ℤ) (h : ℝ) (y₀ y₁ : ℤ), |lineOffset t h (cutSite (k ^ 19) κ y₀)| ≤ 1 →
        |lineOffset t h (cutSite (k ^ 19) (κ + m) y₁)| ≤ 1 →
        ENNReal.ofReal c₁ ≤ P {ω | ∃ π : (latticeGraph 1).Walk (cutSite (k ^ 19) κ y₀)
            (cutSite (k ^ 19) (κ + m) y₁),
          IsLayeredWalk (k ^ 19) κ (κ + m) π ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ -(c₁ * scaleR μ (m * k ^ 19 : ℕ) t) ∧
          ∀ v ∈ π.support, |lineOffset t h v| ≤ C₁ * scaleW μ (m * k ^ 19 : ℕ) t} := by
  exact @layered_trial_of_useful_of_inputs
    @profile_trial_of_useful
    @layeredTime_sub_passageTime_le_of_useful
    @intervalZ_tail_and_freq
    @scaleR_growth
    F _ hU P _ hP μ hμ

end FPPCurvature
