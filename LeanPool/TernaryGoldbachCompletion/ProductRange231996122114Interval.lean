/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange231996122114Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange231996122114Interval.Part01
public import LeanPool.TernaryGoldbachCompletion.ProductRange231996122114Interval.Part02
public import LeanPool.TernaryGoldbachCompletion.ProductRange231996122114Interval.Part03
public import LeanPool.TernaryGoldbachCompletion.ProductRange231996122114Interval.Part04
public import LeanPool.TernaryGoldbachCompletion.ProductRange231996122114Interval.Part05
public import LeanPool.TernaryGoldbachCompletion.ProductRange231996122114Interval.Part06
public import LeanPool.TernaryGoldbachCompletion.ProductRange231996122114Interval.Part07
public import LeanPool.TernaryGoldbachCompletion.ProductRange231996122114Interval.Part08
public import LeanPool.TernaryGoldbachCompletion.ProductRange231996122114Interval.Part09
public import LeanPool.TernaryGoldbachCompletion.ProductRange231996122114Interval.Part10
public import LeanPool.TernaryGoldbachCompletion.ProductRange231996122114Interval.Part11
public import LeanPool.TernaryGoldbachCompletion.ProductRange231996122114Interval.Part12
public import LeanPool.TernaryGoldbachCompletion.ProductRange231996122114Interval.Part13
public import LeanPool.TernaryGoldbachCompletion.ProductRange231996122114Interval.Part14
public import LeanPool.TernaryGoldbachCompletion.ProductRange231996122114Interval.Part15

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange231996122114

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 231996122114 236291089410 :=
  SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join
    (coveredPart0) (coveredPart1)) (SmallGoldbach.join (coveredPart2) (coveredPart3)))
    (SmallGoldbach.join (SmallGoldbach.join (coveredPart4) (coveredPart5)) (SmallGoldbach.join
    (coveredPart6) (coveredPart7)))) (SmallGoldbach.join (SmallGoldbach.join
    (SmallGoldbach.join (coveredPart8) (coveredPart9)) (SmallGoldbach.join (coveredPart10)
    (coveredPart11))) (SmallGoldbach.join (SmallGoldbach.join (coveredPart12) (coveredPart13))
    (SmallGoldbach.join (coveredPart14) (coveredPart15))))

end SmallGoldbach.ProductRange231996122114
