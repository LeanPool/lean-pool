/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange257765925890Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange257765925890Interval.Part01
public import LeanPool.TernaryGoldbachCompletion.ProductRange257765925890Interval.Part02
public import LeanPool.TernaryGoldbachCompletion.ProductRange257765925890Interval.Part03
public import LeanPool.TernaryGoldbachCompletion.ProductRange257765925890Interval.Part04
public import LeanPool.TernaryGoldbachCompletion.ProductRange257765925890Interval.Part05
public import LeanPool.TernaryGoldbachCompletion.ProductRange257765925890Interval.Part06
public import LeanPool.TernaryGoldbachCompletion.ProductRange257765925890Interval.Part07
public import LeanPool.TernaryGoldbachCompletion.ProductRange257765925890Interval.Part08
public import LeanPool.TernaryGoldbachCompletion.ProductRange257765925890Interval.Part09
public import LeanPool.TernaryGoldbachCompletion.ProductRange257765925890Interval.Part10
public import LeanPool.TernaryGoldbachCompletion.ProductRange257765925890Interval.Part11
public import LeanPool.TernaryGoldbachCompletion.ProductRange257765925890Interval.Part12
public import LeanPool.TernaryGoldbachCompletion.ProductRange257765925890Interval.Part13
public import LeanPool.TernaryGoldbachCompletion.ProductRange257765925890Interval.Part14
public import LeanPool.TernaryGoldbachCompletion.ProductRange257765925890Interval.Part15

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange257765925890

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 257765925890 262060893186 :=
  SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join
    (coveredPart0) (coveredPart1)) (SmallGoldbach.join (coveredPart2) (coveredPart3)))
    (SmallGoldbach.join (SmallGoldbach.join (coveredPart4) (coveredPart5)) (SmallGoldbach.join
    (coveredPart6) (coveredPart7)))) (SmallGoldbach.join (SmallGoldbach.join
    (SmallGoldbach.join (coveredPart8) (coveredPart9)) (SmallGoldbach.join (coveredPart10)
    (coveredPart11))) (SmallGoldbach.join (SmallGoldbach.join (coveredPart12) (coveredPart13))
    (SmallGoldbach.join (coveredPart14) (coveredPart15))))

end SmallGoldbach.ProductRange257765925890
