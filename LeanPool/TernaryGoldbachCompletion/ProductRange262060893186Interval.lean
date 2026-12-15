/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange262060893186Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange262060893186Interval.Part01
public import LeanPool.TernaryGoldbachCompletion.ProductRange262060893186Interval.Part02
public import LeanPool.TernaryGoldbachCompletion.ProductRange262060893186Interval.Part03
public import LeanPool.TernaryGoldbachCompletion.ProductRange262060893186Interval.Part04
public import LeanPool.TernaryGoldbachCompletion.ProductRange262060893186Interval.Part05
public import LeanPool.TernaryGoldbachCompletion.ProductRange262060893186Interval.Part06
public import LeanPool.TernaryGoldbachCompletion.ProductRange262060893186Interval.Part07
public import LeanPool.TernaryGoldbachCompletion.ProductRange262060893186Interval.Part08
public import LeanPool.TernaryGoldbachCompletion.ProductRange262060893186Interval.Part09
public import LeanPool.TernaryGoldbachCompletion.ProductRange262060893186Interval.Part10
public import LeanPool.TernaryGoldbachCompletion.ProductRange262060893186Interval.Part11
public import LeanPool.TernaryGoldbachCompletion.ProductRange262060893186Interval.Part12
public import LeanPool.TernaryGoldbachCompletion.ProductRange262060893186Interval.Part13
public import LeanPool.TernaryGoldbachCompletion.ProductRange262060893186Interval.Part14
public import LeanPool.TernaryGoldbachCompletion.ProductRange262060893186Interval.Part15
public import LeanPool.TernaryGoldbachCompletion.ProductRange262060893186Interval.Part16

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange262060893186

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 262060893186 266355860482 :=
  SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join
    (coveredPart0) (coveredPart1)) (SmallGoldbach.join (coveredPart2) (coveredPart3)))
    (SmallGoldbach.join (SmallGoldbach.join (coveredPart4) (coveredPart5)) (SmallGoldbach.join
    (coveredPart6) (coveredPart7)))) (SmallGoldbach.join (SmallGoldbach.join
    (SmallGoldbach.join (coveredPart8) (coveredPart9)) (SmallGoldbach.join (coveredPart10)
    (coveredPart11))) (SmallGoldbach.join (SmallGoldbach.join (coveredPart12) (coveredPart13))
    (SmallGoldbach.join (coveredPart14) (SmallGoldbach.join (coveredPart15)
    (coveredPart16)))))

end SmallGoldbach.ProductRange262060893186
