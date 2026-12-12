/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Quadrant

/-!
# Interior direction

A direction in the relative interior of the unit-sum segment.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

/-- A direction in the relative interior of the unit-sum segment. -/
abbrev InteriorDirection :=
  {ξ : Quadrant // 0 < ξ.1 ∧ 0 < ξ.2 ∧
    (ξ.1 : ℝ) + (ξ.2 : ℝ) = 1}

end LPP.Busemann
