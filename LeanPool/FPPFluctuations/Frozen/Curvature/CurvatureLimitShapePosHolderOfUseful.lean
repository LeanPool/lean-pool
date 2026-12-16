/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module
-- FROZEN_ANCHOR_PREFIX_BEGIN

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import LeanPool.FPPFluctuations.Provider.Curvature.CurvatureLimitShapePosHolderOfUseful
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Logic.Relation
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.OpenGraph
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.Point
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Frozen.Curvature.Defs.OrientedCriticalProb
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SlopeCost

/-! Positive Hölder-continuous curvature of the planar limit shape for useful laws. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- **A-P4** (the curvature sentence of `th:main`): in the chart `t ↦ (1, t) / g(t)`, `|t| ≤ 1`,
which
covers the boundary of the limit shape up to the symmetries of the square, the curvature
`(x'y'' - y'x'') / (x'² + y'²)^{3/2}` is bounded below by a positive constant and Hölder
  continuous. -/
theorem curvature_limitShape_pos_holder_of_useful (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (huse₀ : minWeight F = 0 → F {0} < 1 / 2)
    (huse : 0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb)
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    let x : ℝ → ℝ := fun t => 1 / slopeCost μ t
    let y : ℝ → ℝ := fun t => t / slopeCost μ t
    let κ : ℝ → ℝ := fun t =>
      (deriv x t * iteratedDeriv 2 y t - deriv y t * iteratedDeriv 2 x t) /
        ((deriv x t) ^ 2 + (deriv y t) ^ 2) ^ ((3 : ℝ) / 2)
    ContDiff ℝ 2 x ∧ ContDiff ℝ 2 y ∧
    ∃ c : ℝ, 0 < c ∧ (∀ t ∈ Set.Icc (-1 : ℝ) 1, c ≤ κ t) ∧
      ∃ γ K : ℝ≥0, 0 < γ ∧ HolderOnWith K γ κ (Set.Icc (-1) 1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by
    exact FPPCurvature.Provider.curvature_limitShape_pos_holder_of_useful F hexp huse₀ huse P hP
      μ hμ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end FPPCurvature

end
-- FROZEN_ANCHOR_SUFFIX_END
