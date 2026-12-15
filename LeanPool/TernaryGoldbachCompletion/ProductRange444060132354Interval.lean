/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part00
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part01
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part02
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part03
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part04
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part05
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part06
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part07
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part08
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part09
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part10
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part11
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part12
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part13
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part14
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part15
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part16
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part17
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part18
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part19
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part20
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part21
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part22
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part23
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part24
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part25
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part26
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part27
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part28
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part29
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part30
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part31
public import LeanPool.TernaryGoldbachCompletion.ProductRange444060132354Interval.Part32

/-! # Binary Goldbach on the combined interval -/

@[expose] public section

namespace SmallGoldbach.ProductRange444060132354

/-- The adjoining certificate blocks cover the indicated interval. -/
theorem covered : Covered 444060132354 452650066946 :=
  SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join
    (SmallGoldbach.join (coveredPart0) (coveredPart1)) (SmallGoldbach.join (coveredPart2)
    (coveredPart3))) (SmallGoldbach.join (SmallGoldbach.join (coveredPart4) (coveredPart5))
    (SmallGoldbach.join (coveredPart6) (coveredPart7)))) (SmallGoldbach.join
    (SmallGoldbach.join (SmallGoldbach.join (coveredPart8) (coveredPart9)) (SmallGoldbach.join
    (coveredPart10) (coveredPart11))) (SmallGoldbach.join (SmallGoldbach.join (coveredPart12)
    (coveredPart13)) (SmallGoldbach.join (coveredPart14) (coveredPart15)))))
    (SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join
    (coveredPart16) (coveredPart17)) (SmallGoldbach.join (coveredPart18) (coveredPart19)))
    (SmallGoldbach.join (SmallGoldbach.join (coveredPart20) (coveredPart21))
    (SmallGoldbach.join (coveredPart22) (coveredPart23)))) (SmallGoldbach.join
    (SmallGoldbach.join (SmallGoldbach.join (coveredPart24) (coveredPart25))
    (SmallGoldbach.join (coveredPart26) (coveredPart27))) (SmallGoldbach.join
    (SmallGoldbach.join (coveredPart28) (coveredPart29)) (SmallGoldbach.join (coveredPart30)
    (SmallGoldbach.join (coveredPart31) (coveredPart32))))))

end SmallGoldbach.ProductRange444060132354
