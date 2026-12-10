/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange100462748674Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange100462748674Interval.Part01

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange100462748674

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 100462748674 100999619586 :=
  SmallGoldbach.join (coveredPart0) (coveredPart1)

end SmallGoldbach.ProductRange100462748674
