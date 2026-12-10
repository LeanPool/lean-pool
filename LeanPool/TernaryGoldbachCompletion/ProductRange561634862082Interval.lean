/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange561634862082Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange561634862082Interval.Part01
public import LeanPool.TernaryGoldbachCompletion.ProductRange561634862082Interval.Part02
public import LeanPool.TernaryGoldbachCompletion.ProductRange561634862082Interval.Part03

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange561634862082

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 561634862082 562708603906 :=
  SmallGoldbach.join (SmallGoldbach.join (coveredPart0) (coveredPart1)) (SmallGoldbach.join
    (coveredPart2) (coveredPart3))

end SmallGoldbach.ProductRange561634862082
