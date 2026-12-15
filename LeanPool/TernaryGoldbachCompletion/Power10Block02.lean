/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.Power10Block02.Part00
public import LeanPool.TernaryGoldbachCompletion.Power10Block02.Part01
public import LeanPool.TernaryGoldbachCompletion.Power10Block02.Part02
public import LeanPool.TernaryGoldbachCompletion.Power10Block02.Part03
public import LeanPool.TernaryGoldbachCompletion.Power10Block02.Part04
public import LeanPool.TernaryGoldbachCompletion.Power10Block02.Part05
public import LeanPool.TernaryGoldbachCompletion.Power10Block02.Part06
public import LeanPool.TernaryGoldbachCompletion.Power10Block02.Part07
public import LeanPool.TernaryGoldbachCompletion.Power10Block02.Part08
public import LeanPool.TernaryGoldbachCompletion.Power10Block02.Part09

/-! # Power10Block02

The consecutive finite Goldbach certificate intervals of this block. -/

@[expose] public section

namespace SmallGoldbach.Power10

/-- The certified binary Goldbach interval for this block. -/
theorem block2 : Covered 2516582406 3774873606 :=
  SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join (power10Block02Part0)
    (power10Block02Part1)) (SmallGoldbach.join (power10Block02Part2) (SmallGoldbach.join
    (power10Block02Part3) (power10Block02Part4)))) (SmallGoldbach.join (SmallGoldbach.join
    (power10Block02Part5) (power10Block02Part6)) (SmallGoldbach.join (power10Block02Part7)
    (SmallGoldbach.join (power10Block02Part8) (power10Block02Part9))))

end SmallGoldbach.Power10
