/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange105831457794Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange105831457794Interval.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange105831457794

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 105831457794 106368328706 :=
  SmallGoldbach.join (coveredPart0) (coveredPart1)

end SmallGoldbach.ProductRange105831457794
