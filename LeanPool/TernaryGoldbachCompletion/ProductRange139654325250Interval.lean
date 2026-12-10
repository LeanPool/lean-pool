/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange139654325250Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange139654325250Interval.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange139654325250

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 139654325250 140191196162 :=
  SmallGoldbach.join (coveredPart0) (coveredPart1)

end SmallGoldbach.ProductRange139654325250
