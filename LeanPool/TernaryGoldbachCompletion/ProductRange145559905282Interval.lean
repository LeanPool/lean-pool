/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange145559905282Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange145559905282Interval.Part01
public import LeanPool.TernaryGoldbachCompletion.ProductRange145559905282Interval.Part02
public import LeanPool.TernaryGoldbachCompletion.ProductRange145559905282Interval.Part03
public import LeanPool.TernaryGoldbachCompletion.ProductRange145559905282Interval.Part04
public import LeanPool.TernaryGoldbachCompletion.ProductRange145559905282Interval.Part05
public import LeanPool.TernaryGoldbachCompletion.ProductRange145559905282Interval.Part06
public import LeanPool.TernaryGoldbachCompletion.ProductRange145559905282Interval.Part07
public import LeanPool.TernaryGoldbachCompletion.ProductRange145559905282Interval.Part08
public import LeanPool.TernaryGoldbachCompletion.ProductRange145559905282Interval.Part09

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange145559905282

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 145559905282 148244259842 :=
  SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join (coveredPart0) (coveredPart1))
    (SmallGoldbach.join (coveredPart2) (SmallGoldbach.join (coveredPart3) (coveredPart4))))
    (SmallGoldbach.join (SmallGoldbach.join (coveredPart5) (coveredPart6)) (SmallGoldbach.join
    (coveredPart7) (SmallGoldbach.join (coveredPart8) (coveredPart9))))

end SmallGoldbach.ProductRange145559905282
