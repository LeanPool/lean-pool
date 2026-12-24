/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.DiscreteS.Defs
import LeanPool.KPZDirectedLandscape.TASEP.PsiR.Coefficients

/-! The free discrete factor's spatial cutoff before composition with a hitting kernel. -/

public section

open Set Filter
open scoped BigOperators Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem discreteS_eq_zero_of_lt (t : ℝ) (n : ℕ+) (x z : ℤ) (h : z + n.val < x) :
    discreteS t n x z = 0 := by
  rw [discreteS, psiMode_eq_zero_of_lt t n.val x z h, mul_zero]

end KPZDirectedLandscape.TASEP
