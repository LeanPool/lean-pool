/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb
import LeanPool.FPPLimitShape.CurvatureVariance.Providers.BondCriticalProbPos

/-!
# `CurvatureVariance.bondCriticalProb_pos`

A companion of the main theorem `CurvatureVariance.lintegral_exp_passageTime_le` (Theorem
`thm:main`), stated with Mathlib and the definitions of this directory only: it shows that a
hypothesis of the main theorem can be met, or that an object the hypotheses characterize is unique.
Its proof is `CurvatureVariance.Providers.bondCriticalProb_pos` applied to its binders.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace CurvatureVariance

/-- The critical probability of bond percolation on `ℤ^d`, `d ≥ 2`, is positive, so (W) is
satisfiable (for example by the law `δ_1`). -/
theorem bondCriticalProb_pos {m : ℕ} (hm : 1 ≤ m) : 0 < bondCriticalProb m :=
  by exact CurvatureVariance.Providers.bondCriticalProb_pos hm

end CurvatureVariance
