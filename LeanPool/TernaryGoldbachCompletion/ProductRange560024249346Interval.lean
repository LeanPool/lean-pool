/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange560024249346Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange560024249346Interval.Part01
public import LeanPool.TernaryGoldbachCompletion.ProductRange560024249346Interval.Part02
public import LeanPool.TernaryGoldbachCompletion.ProductRange560024249346Interval.Part03

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange560024249346

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 560024249346 561097991170 :=
  SmallGoldbach.join (SmallGoldbach.join (coveredPart0) (coveredPart1)) (SmallGoldbach.join
    (coveredPart2) (coveredPart3))

end SmallGoldbach.ProductRange560024249346
