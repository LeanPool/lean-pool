/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.Power10Block01.Part00
public import LeanPool.TernaryGoldbachCompletion.Power10Block01.Part01
public import LeanPool.TernaryGoldbachCompletion.Power10Block01.Part02
public import LeanPool.TernaryGoldbachCompletion.Power10Block01.Part03
public import LeanPool.TernaryGoldbachCompletion.Power10Block01.Part04
public import LeanPool.TernaryGoldbachCompletion.Power10Block01.Part05
public import LeanPool.TernaryGoldbachCompletion.Power10Block01.Part06
public import LeanPool.TernaryGoldbachCompletion.Power10Block01.Part07
public import LeanPool.TernaryGoldbachCompletion.Power10Block01.Part08
public import LeanPool.TernaryGoldbachCompletion.Power10Block01.Part09

/-! # Power10Block01

The consecutive finite Goldbach certificate intervals of this block. -/

@[expose] public section

namespace SmallGoldbach.Power10

/-- The certified binary Goldbach interval for this block. -/
theorem block1 : Covered 1258291206 2516582406 :=
  SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join (power10Block01Part0)
    (power10Block01Part1)) (SmallGoldbach.join (power10Block01Part2) (SmallGoldbach.join
    (power10Block01Part3) (power10Block01Part4)))) (SmallGoldbach.join (SmallGoldbach.join
    (power10Block01Part5) (power10Block01Part6)) (SmallGoldbach.join (power10Block01Part7)
    (SmallGoldbach.join (power10Block01Part8) (power10Block01Part9))))

end SmallGoldbach.Power10
