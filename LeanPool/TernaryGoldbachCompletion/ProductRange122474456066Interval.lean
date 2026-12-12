/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange122474456066Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange122474456066Interval.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange122474456066

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 122474456066 123011326978 :=
  SmallGoldbach.join (coveredPart0) (coveredPart1)

end SmallGoldbach.ProductRange122474456066
