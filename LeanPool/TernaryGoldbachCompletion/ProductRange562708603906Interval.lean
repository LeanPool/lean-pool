/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange562708603906Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange562708603906Interval.Part01
public import LeanPool.TernaryGoldbachCompletion.ProductRange562708603906Interval.Part02

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange562708603906

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 562708603906 563245474818 :=
  SmallGoldbach.join (coveredPart0) (SmallGoldbach.join (coveredPart1) (coveredPart2))

end SmallGoldbach.ProductRange562708603906
