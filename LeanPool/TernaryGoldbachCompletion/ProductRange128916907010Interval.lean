/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange128916907010Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange128916907010Interval.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange128916907010

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 128916907010 129453777922 :=
  SmallGoldbach.join (coveredPart0) (coveredPart1)

end SmallGoldbach.ProductRange128916907010
