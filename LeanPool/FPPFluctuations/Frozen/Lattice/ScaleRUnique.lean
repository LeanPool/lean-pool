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

/-! Uniqueness of the positive solution of the scale equation. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- **D-R2.** The positive solution of `s d_t(R²/s) = R` is unique, for every norm (intrinsic.tex
l.106, scales.tex l.89; strict convexity is not needed, AUD-29). -/
theorem scaleR_unique (μ : PtNorm 1) {s : ℝ} (hs : 0 < s) (t R : ℝ) (hR : 0 < R)
    (h : s * secondDiff μ t (R ^ 2 / s) = R) : R = scaleR μ s t :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FPPLattice.Provider.scaleR_unique μ hs t R hR h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end FPPLattice

end
-- FROZEN_ANCHOR_SUFFIX_END
