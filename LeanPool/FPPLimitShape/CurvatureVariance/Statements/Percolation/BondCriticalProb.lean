/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.PercolationProb

/-!
# `CurvatureVariance.bondCriticalProb`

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

/-- The critical probability `p_c(d) = sup {p : θ(p) = 0}` of bond percolation on `ℤ^d`
(the introduction; Kesten's `p_H`). -/
noncomputable def bondCriticalProb (m : ℕ) : ℝ :=
  sSup (Subtype.val '' {p : unitInterval | percolationProb m p = 0})

end CurvatureVariance
