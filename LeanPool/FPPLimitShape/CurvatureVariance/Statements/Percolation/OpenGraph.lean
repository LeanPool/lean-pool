/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.Edge
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.LatticeGraph
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.Vertex

/-!
# `CurvatureVariance.openGraph`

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

/-- The open subgraph of bond percolation on `ℤ^d`: the graph whose edges are the open edges,
those of the set `S` of nearest-neighbour edges. -/
def openGraph (m : ℕ) (S : Set (Edge m)) : SimpleGraph (Vertex m) :=
  SimpleGraph.fromEdgeSet ((↑) '' S)

end CurvatureVariance
