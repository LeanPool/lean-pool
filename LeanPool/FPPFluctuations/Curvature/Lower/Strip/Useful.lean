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
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SlopeCost
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Curvature.Lower.Strip.Comparison
import LeanPool.FPPFluctuations.Curvature.Upper.Smooth.Useful

/-! # Strip passage time comparison under a useful law. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology
open SimpleGraph

/-- `s:strip` / `s:stripbd` (pl:1315–1324): strip versus free passage time, under a slope bound on
`g'` instead of strict convexity. (The lower half `T ≤ D` is the landed
  `passageTime_le_stripTime`.) -/
theorem measure_stripTime_gt_passageTime_add_le_of_useful (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, ∃ Cq : ℝ, 0 < Cq ∧ ∀ n : ℕ, 2 ≤ n → ∀ a i z : ℤ,
      |deriv (slopeCost μ) (((z : ℝ) - i) / n)| ≤ μ.val (pt2 0 1) - κ →
        P {ω | (passageTime ω (vtx a i) (vtx (a + n) z) : ℝ≥0∞) +
              ENNReal.ofReal (C * Real.log n ^ C) <
            stripTime a (a + n) ω (vtx a i) (vtx (a + n) z)} ≤
          ENNReal.ofReal (Cq * (n : ℝ) ^ (-q)) := by
  exact measure_stripTime_gt_passageTime_add_le_of_useful_of_inputs
    secondDiff_le_rpow_and_isC1HolderOnCircle
    F hU P hP μ hμ κ hκ

end FPPCurvature
