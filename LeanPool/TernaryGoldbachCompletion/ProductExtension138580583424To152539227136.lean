/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange138580583426Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange139117454338Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange139654325250Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange140191196162Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange140728067074Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange141264937986Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange145559905282Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange148244259842Interval

/-! # ProductExtension138580583424To152539227136

Part of the certified ternary Goldbach development. -/

@[expose] public section

namespace SmallGoldbach.ProductExtension138580583424To152539227136
theorem covered : SmallGoldbach.Covered 138580583426 152539227138 := (SmallGoldbach.join
  (SmallGoldbach.join (SmallGoldbach.join SmallGoldbach.ProductRange138580583426.covered
  SmallGoldbach.ProductRange139117454338.covered) (SmallGoldbach.join
  SmallGoldbach.ProductRange139654325250.covered SmallGoldbach.ProductRange140191196162.covered))
  (SmallGoldbach.join (SmallGoldbach.join SmallGoldbach.ProductRange140728067074.covered
  SmallGoldbach.ProductRange141264937986.covered) (SmallGoldbach.join
  SmallGoldbach.ProductRange145559905282.covered SmallGoldbach.ProductRange148244259842.covered)))
end SmallGoldbach.ProductExtension138580583424To152539227136
