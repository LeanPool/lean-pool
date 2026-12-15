/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange127306294274Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange127306294274Interval.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange127306294274

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 127306294274 127843165186 :=
  SmallGoldbach.join (coveredPart0) (coveredPart1)

end SmallGoldbach.ProductRange127306294274
