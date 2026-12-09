/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Providers.Percolation.HalfLeBondCriticalProb

/-!
# `half_le_bondCriticalProb`

Source: `sources/strict/proof.md` line 39 (Harris lower half).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict

/-- Harris's lower bound for the planar bond threshold. -/
theorem half_le_bondCriticalProb :
    (1 / 2 : ℝ) ≤ CurvatureVariance.bondCriticalProb 1 :=
  AhlbergHoffman.Strict.Providers.Percolation.HalfLeBondCriticalProb.half_le_bondCriticalProb
end AhlbergHoffman.Strict
