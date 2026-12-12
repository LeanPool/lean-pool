/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.Power10Block04.Part00
public import LeanPool.TernaryGoldbachCompletion.Power10Block04.Part01
public import LeanPool.TernaryGoldbachCompletion.Power10Block04.Part02
public import LeanPool.TernaryGoldbachCompletion.Power10Block04.Part03
public import LeanPool.TernaryGoldbachCompletion.Power10Block04.Part04
public import LeanPool.TernaryGoldbachCompletion.Power10Block04.Part05
public import LeanPool.TernaryGoldbachCompletion.Power10Block04.Part06
public import LeanPool.TernaryGoldbachCompletion.Power10Block04.Part07
public import LeanPool.TernaryGoldbachCompletion.Power10Block04.Part08
public import LeanPool.TernaryGoldbachCompletion.Power10Block04.Part09

/-! # Power10Block04

The consecutive finite Goldbach certificate intervals of this block. -/

@[expose] public section

namespace SmallGoldbach.Power10

/-- The certified binary Goldbach interval for this block. -/
theorem block4 : Covered 5033164806 6291456006 :=
  SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join (power10Block04Part0)
    (power10Block04Part1)) (SmallGoldbach.join (power10Block04Part2) (SmallGoldbach.join
    (power10Block04Part3) (power10Block04Part4)))) (SmallGoldbach.join (SmallGoldbach.join
    (power10Block04Part5) (power10Block04Part6)) (SmallGoldbach.join (power10Block04Part7)
    (SmallGoldbach.join (power10Block04Part8) (power10Block04Part9))))

end SmallGoldbach.Power10
