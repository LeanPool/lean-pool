/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange120326972418Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange120326972418Interval.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange120326972418

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 120326972418 120863843330 :=
  SmallGoldbach.join (coveredPart0) (coveredPart1)

end SmallGoldbach.ProductRange120326972418
