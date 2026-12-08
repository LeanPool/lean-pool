/-
Copyright (c) 2026 Vjekoslav Kovač. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vjekoslav Kovač
-/

-- Adapted from the upstream formalization for Lean Pool.

module

public import LeanPool.CarberyRectangle.Schedule
public import LeanPool.CarberyRectangle.NewCorners

/-! The assignment of reserved words satisfies every coordinate hypothesis
of the revised four - corner argument. -/

@[expose] public section
namespace Carbery.Schedule

/-- The scheduled fields and cylinders satisfy the hypotheses of the corner estimate. -/
noncomputable def selection (s R : ℕ) (hs : 0 < s) :
    GridSelection (before s R) s (Label R) where
  level := level s
  X := X s hs
  level_inj := level_inj s
  s_le := s_le_degree s
  level_le := level_le_ambient s
  high hx := X_high hx
  one hx := X_one hx
  parallel_tags _ _ := X_parallel_tags
  cylinder_disjoint _ := X_cylinder_disjoint

end Carbery.Schedule
