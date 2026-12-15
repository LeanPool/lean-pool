/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange116568876034Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange116568876034Interval.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange116568876034

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 116568876034 117105746946 :=
  SmallGoldbach.join (coveredPart0) (coveredPart1)

end SmallGoldbach.ProductRange116568876034
