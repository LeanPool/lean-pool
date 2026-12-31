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
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Algebra.Order.Round
import LeanPool.FPPFluctuations.Curvature.Profile.Compact.Uniform
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Finw08
import LeanPool.FPPFluctuations.Curvature.Lower.Angle.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Compact.Trial
import LeanPool.FPPFluctuations.Curvature.Profile.Strip.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Compact.Dual
import LeanPool.FPPFluctuations.Curvature.Profile.Double.Finw08

/-! Unconditional exports for CE-COMPACT. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- g:compact (pl:2492–2496), strip `[a, a + s]`, reference line through `(0, h)`. -/
theorem profile_compact_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (B : ℝ) :
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 2 ≤ s →
      ∀ a : ℤ, ∀ h v : ℝ, 1 ≤ v →
      P {ω | ∃ x y : Vertex 1, x.1 = a ∧ y.1 = a + s ∧
          |lineOffset t h x| ≤ B * scaleW μ s t ∧ |lineOffset t h y| ≤ B * scaleW μ s t ∧
          v * scaleR μ s t <
            |(stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x)| +
            |(passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))) := by
  exact @profile_compact_of_useful_of_inputs
    @profile_cost_window_of_useful
    @profileE_profileK_bounds_of_useful
    @strictConvex_timeConstant_of_useful
    @scaleR_growth
    F _ hU P _ hP μ hμ B

/-- g:trial (pl:2497–2502): strip costs between rounded sites of the reference line, and free
costs after a rounding change of at most `R` in each coordinate. -/
theorem profile_trial_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, N ≤ s → ∀ a : ℤ, ∀ h : ℝ,
      ENNReal.ofReal c ≤ P {ω |
        (stripTime a (a + s) ω (vtx a (round (t * a + h))) (vtx (a + s) (round (t * (a + s) +
        h)))).toReal -
          tangentLine μ t (deriv (slopeCost μ) t)
            (vtx (a + s) (round (t * (a + s) + h)) - vtx a (round (t * a + h))) <
          -(c * scaleR μ s t)}) ∧
    ∀ R : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, N ≤ s → ∀ a : ℤ,
      ∀ h : ℝ, ∀ x y : Vertex 1, |x.1 - a| ≤ R → |x.2 0 - round (t * a + h)| ≤ R →
        |y.1 - (a + s)| ≤ R → |y.2 0 - round (t * (a + s) + h)| ≤ R →
        ENNReal.ofReal c ≤ P {ω | (passageTime ω x y : ℝ) -
          tangentLine μ t (deriv (slopeCost μ) t) (y - x) < -(c * scaleR μ s t)} := by
  exact @profile_trial_of_useful_of_inputs
    @measure_passageTime_lt_sub_scaleR
    @scaleR_growth
    @measure_stripTime_sub_passageTime_stretched_of_useful
    F _ hU P _ hP μ hμ

/-- g:dual (pl:2505–2508). -/
theorem dualSlopeCost_hasDerivAt_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ p : ℝ, |p| < μ.val (pt2 0 1) → ∃ tp : ℝ,
      (∀ t : ℝ, deriv (slopeCost μ) t = p ↔ t = tp) ∧
      (∀ t : ℝ, slopeCost μ tp - p * tp ≤ slopeCost μ t - p * t) ∧
      dualSlopeCost μ p = slopeCost μ tp - p * tp ∧
      HasDerivAt (dualSlopeCost μ) (-tp) p := by
  exact @dualSlopeCost_hasDerivAt_of_useful_of_inputs
    @strictConvex_timeConstant_of_useful
    @slopeCost_deriv_adjacent_doubling_of_useful
    F _ hU P _ hP μ hμ

/-- The margin of the dual chart (g:dual on `|p| < μ(e₂)`, D-28.2): tilts `g'(t) + x` with
`|t| ≤ 5/4`, `|x| ≤ κ` stay in the domain `|p| < μ(e₂)`. -/
theorem abs_deriv_slopeCost_add_lt_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ x : ℝ, |x| ≤ κ →
      |deriv (slopeCost μ) t + x| < μ.val (pt2 0 1) := by
  exact @abs_deriv_slopeCost_add_lt_of_useful_of_inputs
    @exists_abs_deriv_slopeCost_le_of_useful
    F _ hU P _ hP μ hμ

end FPPCurvature
