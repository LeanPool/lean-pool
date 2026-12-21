/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.PsiR.Defs2
public import Mathlib.Data.PNat.Basic

/-! The free discrete factor of MQR (2.28), in the small-circle mode convention. -/

@[expose] public section

open Set Filter
open scoped BigOperators Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The discrete `S` kernel from the mode function and the exponential time factor. -/
noncomputable def discreteS (t : ℝ) (n : ℕ+) (x z : ℤ) : ℝ :=
  Real.exp (t / 2) * psiMode t (n.val : ℤ) x z

end KPZDirectedLandscape.TASEP
