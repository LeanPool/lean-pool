/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.LatticeBridge
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.CriticalLowerBound

/-! # Harris's lower bound on the FPPVariance planar bond threshold -/

public section

namespace AhlbergHoffman.Strict.Providers.Percolation.HalfLeBondCriticalProb

/-- Harris's lower bound, for the critical probability `CurvatureVariance.bondCriticalProb 1` of
FPP-variance. -/
theorem half_le_bondCriticalProb :
    (1 / 2 : ℝ) ≤ CurvatureVariance.bondCriticalProb 1 := by
  rw [AhlbergHoffman.Strict.Percolation.bondCriticalProb_eq_criticalProb]
  exact AhlbergHoffman.Strict.Percolation.half_le_criticalProb_Z2_holds

end AhlbergHoffman.Strict.Providers.Percolation.HalfLeBondCriticalProb
