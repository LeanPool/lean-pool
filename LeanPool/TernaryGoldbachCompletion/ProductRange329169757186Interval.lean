/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange329169757186Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange329169757186Interval.Part01
public import LeanPool.TernaryGoldbachCompletion.ProductRange329169757186Interval.Part02
public import LeanPool.TernaryGoldbachCompletion.ProductRange329169757186Interval.Part03
public import LeanPool.TernaryGoldbachCompletion.ProductRange329169757186Interval.Part04
public import LeanPool.TernaryGoldbachCompletion.ProductRange329169757186Interval.Part05
public import LeanPool.TernaryGoldbachCompletion.ProductRange329169757186Interval.Part06
public import LeanPool.TernaryGoldbachCompletion.ProductRange329169757186Interval.Part07
public import LeanPool.TernaryGoldbachCompletion.ProductRange329169757186Interval.Part08
public import LeanPool.TernaryGoldbachCompletion.ProductRange329169757186Interval.Part09
public import LeanPool.TernaryGoldbachCompletion.ProductRange329169757186Interval.Part10
public import LeanPool.TernaryGoldbachCompletion.ProductRange329169757186Interval.Part11

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange329169757186

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 329169757186 332390982658 :=
  SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join (coveredPart0)
    (SmallGoldbach.join (coveredPart1) (coveredPart2))) (SmallGoldbach.join (coveredPart3)
    (SmallGoldbach.join (coveredPart4) (coveredPart5)))) (SmallGoldbach.join
    (SmallGoldbach.join (coveredPart6) (SmallGoldbach.join (coveredPart7) (coveredPart8)))
    (SmallGoldbach.join (coveredPart9) (SmallGoldbach.join (coveredPart10) (coveredPart11))))

end SmallGoldbach.ProductRange329169757186
