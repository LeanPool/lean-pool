/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange128380036098Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange128380036098Interval.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange128380036098

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 128380036098 128916907010 :=
  SmallGoldbach.join (coveredPart0) (coveredPart1)

end SmallGoldbach.ProductRange128380036098
