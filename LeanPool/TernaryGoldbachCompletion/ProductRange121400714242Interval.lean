/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange121400714242Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange121400714242Interval.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange121400714242

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 121400714242 121937585154 :=
  SmallGoldbach.join (coveredPart0) (coveredPart1)

end SmallGoldbach.ProductRange121400714242
