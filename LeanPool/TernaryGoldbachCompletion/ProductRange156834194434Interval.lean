/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange156834194434Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange156834194434Interval.Part01
public import LeanPool.TernaryGoldbachCompletion.ProductRange156834194434Interval.Part02
public import LeanPool.TernaryGoldbachCompletion.ProductRange156834194434Interval.Part03
public import LeanPool.TernaryGoldbachCompletion.ProductRange156834194434Interval.Part04
public import LeanPool.TernaryGoldbachCompletion.ProductRange156834194434Interval.Part05
public import LeanPool.TernaryGoldbachCompletion.ProductRange156834194434Interval.Part06
public import LeanPool.TernaryGoldbachCompletion.ProductRange156834194434Interval.Part07
public import LeanPool.TernaryGoldbachCompletion.ProductRange156834194434Interval.Part08
public import LeanPool.TernaryGoldbachCompletion.ProductRange156834194434Interval.Part09
public import LeanPool.TernaryGoldbachCompletion.ProductRange156834194434Interval.Part10
public import LeanPool.TernaryGoldbachCompletion.ProductRange156834194434Interval.Part11
public import LeanPool.TernaryGoldbachCompletion.ProductRange156834194434Interval.Part12
public import LeanPool.TernaryGoldbachCompletion.ProductRange156834194434Interval.Part13

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange156834194434

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 156834194434 160592290818 :=
  SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join (coveredPart0)
    (SmallGoldbach.join (coveredPart1) (coveredPart2))) (SmallGoldbach.join
    (SmallGoldbach.join (coveredPart3) (coveredPart4)) (SmallGoldbach.join (coveredPart5)
    (coveredPart6)))) (SmallGoldbach.join (SmallGoldbach.join (coveredPart7)
    (SmallGoldbach.join (coveredPart8) (coveredPart9))) (SmallGoldbach.join
    (SmallGoldbach.join (coveredPart10) (coveredPart11)) (SmallGoldbach.join (coveredPart12)
    (coveredPart13))))

end SmallGoldbach.ProductRange156834194434
