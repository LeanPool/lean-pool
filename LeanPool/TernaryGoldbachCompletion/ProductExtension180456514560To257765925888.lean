/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange180456514562Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange184751481858Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange189046449154Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange193341416450Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange197636383746Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange201931351042Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange206226318338Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange210521285634Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange214816252930Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange219111220226Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange223406187522Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange227701154818Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange231996122114Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange236291089410Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange240586056706Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange244881024002Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange249175991298Interval
public import LeanPool.TernaryGoldbachCompletion.ProductRange253470958594Interval

/-! # ProductExtension180456514560To257765925888

Part of the certified ternary Goldbach development. -/

@[expose] public section

namespace SmallGoldbach.ProductExtension180456514560To257765925888
theorem covered : SmallGoldbach.Covered 180456514562 257765925890 := (SmallGoldbach.join
  (SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join
  SmallGoldbach.ProductRange180456514562.covered SmallGoldbach.ProductRange184751481858.covered)
  (SmallGoldbach.join SmallGoldbach.ProductRange189046449154.covered
  SmallGoldbach.ProductRange193341416450.covered)) (SmallGoldbach.join (SmallGoldbach.join
  SmallGoldbach.ProductRange197636383746.covered SmallGoldbach.ProductRange201931351042.covered)
  (SmallGoldbach.join SmallGoldbach.ProductRange206226318338.covered (SmallGoldbach.join
  SmallGoldbach.ProductRange210521285634.covered
  SmallGoldbach.ProductRange214816252930.covered)))) (SmallGoldbach.join (SmallGoldbach.join
  (SmallGoldbach.join SmallGoldbach.ProductRange219111220226.covered
  SmallGoldbach.ProductRange223406187522.covered) (SmallGoldbach.join
  SmallGoldbach.ProductRange227701154818.covered SmallGoldbach.ProductRange231996122114.covered))
  (SmallGoldbach.join (SmallGoldbach.join SmallGoldbach.ProductRange236291089410.covered
  SmallGoldbach.ProductRange240586056706.covered) (SmallGoldbach.join
  SmallGoldbach.ProductRange244881024002.covered (SmallGoldbach.join
  SmallGoldbach.ProductRange249175991298.covered
  SmallGoldbach.ProductRange253470958594.covered)))))
end SmallGoldbach.ProductExtension180456514560To257765925888
