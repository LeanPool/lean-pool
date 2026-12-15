/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange152539227138Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange156834194434Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange160592290818Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange161129161730Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange162739774466Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange163276645378Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange167571612674Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange171866579970Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange176161547266Interval

/-! # ProductExtension152539227136To180456514560

Part of the certified ternary Goldbach development. -/

@[expose] public section

namespace SmallGoldbach.ProductExtension152539227136To180456514560
theorem covered : SmallGoldbach.Covered 152539227138 180456514562 := (SmallGoldbach.join
  (SmallGoldbach.join (SmallGoldbach.join SmallGoldbach.ProductRange152539227138.covered
  SmallGoldbach.ProductRange156834194434.covered) (SmallGoldbach.join
  SmallGoldbach.ProductRange160592290818.covered SmallGoldbach.ProductRange161129161730.covered))
  (SmallGoldbach.join (SmallGoldbach.join SmallGoldbach.ProductRange162739774466.covered
  SmallGoldbach.ProductRange163276645378.covered) (SmallGoldbach.join
  SmallGoldbach.ProductRange167571612674.covered (SmallGoldbach.join
  SmallGoldbach.ProductRange171866579970.covered
  SmallGoldbach.ProductRange176161547266.covered))))
end SmallGoldbach.ProductExtension152539227136To180456514560
