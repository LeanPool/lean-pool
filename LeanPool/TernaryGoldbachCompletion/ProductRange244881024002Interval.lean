/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange244881024002Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange244881024002Interval.Part01
public import LeanPool.TernaryGoldbachCompletion.ProductRange244881024002Interval.Part02
public import LeanPool.TernaryGoldbachCompletion.ProductRange244881024002Interval.Part03
public import LeanPool.TernaryGoldbachCompletion.ProductRange244881024002Interval.Part04
public import LeanPool.TernaryGoldbachCompletion.ProductRange244881024002Interval.Part05
public import LeanPool.TernaryGoldbachCompletion.ProductRange244881024002Interval.Part06
public import LeanPool.TernaryGoldbachCompletion.ProductRange244881024002Interval.Part07
public import LeanPool.TernaryGoldbachCompletion.ProductRange244881024002Interval.Part08
public import LeanPool.TernaryGoldbachCompletion.ProductRange244881024002Interval.Part09
public import LeanPool.TernaryGoldbachCompletion.ProductRange244881024002Interval.Part10
public import LeanPool.TernaryGoldbachCompletion.ProductRange244881024002Interval.Part11
public import LeanPool.TernaryGoldbachCompletion.ProductRange244881024002Interval.Part12
public import LeanPool.TernaryGoldbachCompletion.ProductRange244881024002Interval.Part13
public import LeanPool.TernaryGoldbachCompletion.ProductRange244881024002Interval.Part14
public import LeanPool.TernaryGoldbachCompletion.ProductRange244881024002Interval.Part15

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange244881024002

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 244881024002 249175991298 :=
  SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join
    (coveredPart0) (coveredPart1)) (SmallGoldbach.join (coveredPart2) (coveredPart3)))
    (SmallGoldbach.join (SmallGoldbach.join (coveredPart4) (coveredPart5)) (SmallGoldbach.join
    (coveredPart6) (coveredPart7)))) (SmallGoldbach.join (SmallGoldbach.join
    (SmallGoldbach.join (coveredPart8) (coveredPart9)) (SmallGoldbach.join (coveredPart10)
    (coveredPart11))) (SmallGoldbach.join (SmallGoldbach.join (coveredPart12) (coveredPart13))
    (SmallGoldbach.join (coveredPart14) (coveredPart15))))

end SmallGoldbach.ProductRange244881024002
