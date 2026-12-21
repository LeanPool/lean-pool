/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Newton.Coefficients

/-! The one-sided exponential kernel at signed time, as in MQR (2.10). -/

@[expose] public section

namespace KPZDirectedLandscape.TASEP

/-- The `R` kernel written as a Poisson coefficient times the spatial weight. -/
noncomputable def rKernel (t : ℝ) (x y : ℤ) : ℝ :=
  (2 : ℝ) ^ (y - x) * poissonCoeff t (x - y)

end KPZDirectedLandscape.TASEP
