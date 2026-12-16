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
public import Mathlib.Probability.Distributions.SetBernoulli
import LeanPool.FPPFluctuations.Lattice.Scale
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strict
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.Point
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SecondDiff
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.ScaleR

/-! The positive scale satisfies its defining second-difference equation. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- **D-R1.** For every norm and `s > 0`, `scaleR μ s t` is a positive solution of
`s d_t(R²/s) = R`. -/
theorem scaleR_spec (μ : PtNorm 1) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    0 < scaleR μ s t ∧ s * secondDiff μ t (scaleR μ s t ^ 2 / s) = scaleR μ s t :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FPPLattice.Provider.scaleR_spec μ hs t
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end FPPLattice

end
-- FROZEN_ANCHOR_SUFFIX_END
