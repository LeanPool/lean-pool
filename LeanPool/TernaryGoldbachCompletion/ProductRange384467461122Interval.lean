/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange384467461122Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange384467461122Interval.Part01
public import LeanPool.TernaryGoldbachCompletion.ProductRange384467461122Interval.Part02
public import LeanPool.TernaryGoldbachCompletion.ProductRange384467461122Interval.Part03
public import LeanPool.TernaryGoldbachCompletion.ProductRange384467461122Interval.Part04
public import LeanPool.TernaryGoldbachCompletion.ProductRange384467461122Interval.Part05
public import LeanPool.TernaryGoldbachCompletion.ProductRange384467461122Interval.Part06
public import LeanPool.TernaryGoldbachCompletion.ProductRange384467461122Interval.Part07
public import LeanPool.TernaryGoldbachCompletion.ProductRange384467461122Interval.Part08
public import LeanPool.TernaryGoldbachCompletion.ProductRange384467461122Interval.Part09
public import LeanPool.TernaryGoldbachCompletion.ProductRange384467461122Interval.Part10
public import LeanPool.TernaryGoldbachCompletion.ProductRange384467461122Interval.Part11
public import LeanPool.TernaryGoldbachCompletion.ProductRange384467461122Interval.Part12
public import LeanPool.TernaryGoldbachCompletion.ProductRange384467461122Interval.Part13
public import LeanPool.TernaryGoldbachCompletion.ProductRange384467461122Interval.Part14
public import LeanPool.TernaryGoldbachCompletion.ProductRange384467461122Interval.Part15

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange384467461122

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 384467461122 388762428418 :=
  SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join
    (coveredPart0) (coveredPart1)) (SmallGoldbach.join (coveredPart2) (coveredPart3)))
    (SmallGoldbach.join (SmallGoldbach.join (coveredPart4) (coveredPart5)) (SmallGoldbach.join
    (coveredPart6) (coveredPart7)))) (SmallGoldbach.join (SmallGoldbach.join
    (SmallGoldbach.join (coveredPart8) (coveredPart9)) (SmallGoldbach.join (coveredPart10)
    (coveredPart11))) (SmallGoldbach.join (SmallGoldbach.join (coveredPart12) (coveredPart13))
    (SmallGoldbach.join (coveredPart14) (coveredPart15))))

end SmallGoldbach.ProductRange384467461122
