/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange133748745218Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange133748745218Interval.Part01
public import LeanPool.TernaryGoldbachCompletion.ProductRange133748745218Interval.Part02

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange133748745218

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 133748745218 134285616130 :=
  SmallGoldbach.join (coveredPart0) (SmallGoldbach.join (coveredPart1) (coveredPart2))

end SmallGoldbach.ProductRange133748745218
