/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strict
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.Point
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SecondDiff

/-! The length scale associated with a slope parameter. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- The fluctuation scale `R(s,t)`, the positive solution of `s d_t(R²/s) = R` (intrinsic.tex
l.101–106, scales.tex l.85–89). It is defined as the largest `R > 0` with `s d_t(R²/s) ≤ R`;
for every norm and `s > 0` this `R` solves the equation (`scaleR_spec`) and is its only positive
solution (`scaleR_unique`). -/
noncomputable def scaleR (μ : PtNorm 1) (s t : ℝ) : ℝ :=
  sSup {R : ℝ | 0 < R ∧ s * secondDiff μ t (R ^ 2 / s) ≤ R}

end FPPLattice

end
