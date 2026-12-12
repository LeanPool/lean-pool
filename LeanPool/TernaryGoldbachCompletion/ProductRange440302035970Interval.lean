/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange440302035970Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange440302035970Interval.Part01
public import LeanPool.TernaryGoldbachCompletion.ProductRange440302035970Interval.Part02
public import LeanPool.TernaryGoldbachCompletion.ProductRange440302035970Interval.Part03
public import LeanPool.TernaryGoldbachCompletion.ProductRange440302035970Interval.Part04
public import LeanPool.TernaryGoldbachCompletion.ProductRange440302035970Interval.Part05
public import LeanPool.TernaryGoldbachCompletion.ProductRange440302035970Interval.Part06
public import LeanPool.TernaryGoldbachCompletion.ProductRange440302035970Interval.Part07
public import LeanPool.TernaryGoldbachCompletion.ProductRange440302035970Interval.Part08
public import LeanPool.TernaryGoldbachCompletion.ProductRange440302035970Interval.Part09
public import LeanPool.TernaryGoldbachCompletion.ProductRange440302035970Interval.Part10
public import LeanPool.TernaryGoldbachCompletion.ProductRange440302035970Interval.Part11
public import LeanPool.TernaryGoldbachCompletion.ProductRange440302035970Interval.Part12
public import LeanPool.TernaryGoldbachCompletion.ProductRange440302035970Interval.Part13
public import LeanPool.TernaryGoldbachCompletion.ProductRange440302035970Interval.Part14

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange440302035970

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 440302035970 444060132354 :=
  SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join (coveredPart0)
    (SmallGoldbach.join (coveredPart1) (coveredPart2))) (SmallGoldbach.join
    (SmallGoldbach.join (coveredPart3) (coveredPart4)) (SmallGoldbach.join (coveredPart5)
    (coveredPart6)))) (SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join
    (coveredPart7) (coveredPart8)) (SmallGoldbach.join (coveredPart9) (coveredPart10)))
    (SmallGoldbach.join (SmallGoldbach.join (coveredPart11) (coveredPart12))
    (SmallGoldbach.join (coveredPart13) (coveredPart14))))

end SmallGoldbach.ProductRange440302035970
