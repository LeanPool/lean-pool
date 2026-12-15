/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.Edge
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.Vertex
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.OpenGraph

/-!
# `CurvatureVariance.percolationProb`

One of the definitions in which the statements of this library are written: the main theorem
`CurvatureVariance.lintegral_exp_passageTime_le` (Theorem `thm:main`), its corollary
`CurvatureVariance.evariance_passageTime_floorVertex_le_uniform`, the theorem at one direction
`CurvatureVariance.evariance_passageTime_floorVertex_le`, the results the paper cites and their
companions. Each statement and each definition is in a file of its own, and depends only on Mathlib
and on these definitions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace CurvatureVariance

/-- The percolation probability `θ(p)` of bond percolation on `ℤ^d`: under the product law in
which each nearest-neighbour edge is open independently with probability `p` (Mathlib's
`setBernoulli`, the law of the random set of open edges), the probability that the open cluster
of the origin is infinite. -/
noncomputable def percolationProb (m : ℕ) (p : unitInterval) : ℝ≥0∞ :=
  setBernoulli (Set.univ : Set (Edge m)) p {S | {x | (openGraph m S).Reachable 0 x}.Infinite}

end CurvatureVariance
