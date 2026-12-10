/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange161129161730Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange161129161730Interval.Part01
public import LeanPool.TernaryGoldbachCompletion.ProductRange161129161730Interval.Part02
public import LeanPool.TernaryGoldbachCompletion.ProductRange161129161730Interval.Part03
public import LeanPool.TernaryGoldbachCompletion.ProductRange161129161730Interval.Part04
public import LeanPool.TernaryGoldbachCompletion.ProductRange161129161730Interval.Part05

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange161129161730

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 161129161730 162739774466 :=
  SmallGoldbach.join (SmallGoldbach.join (coveredPart0) (SmallGoldbach.join (coveredPart1)
    (coveredPart2))) (SmallGoldbach.join (coveredPart3) (SmallGoldbach.join (coveredPart4)
    (coveredPart5)))

end SmallGoldbach.ProductRange161129161730
