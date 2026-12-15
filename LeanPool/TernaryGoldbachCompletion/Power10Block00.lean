/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.Power10Block00.Part00
public import LeanPool.TernaryGoldbachCompletion.Power10Block00.Part01
public import LeanPool.TernaryGoldbachCompletion.Power10Block00.Part02
public import LeanPool.TernaryGoldbachCompletion.Power10Block00.Part03
public import LeanPool.TernaryGoldbachCompletion.Power10Block00.Part04
public import LeanPool.TernaryGoldbachCompletion.Power10Block00.Part05
public import LeanPool.TernaryGoldbachCompletion.Power10Block00.Part06
public import LeanPool.TernaryGoldbachCompletion.Power10Block00.Part07
public import LeanPool.TernaryGoldbachCompletion.Power10Block00.Part08
public import LeanPool.TernaryGoldbachCompletion.Power10Block00.Part09

/-! # Power10Block00

The consecutive finite Goldbach certificate intervals of this block. -/

@[expose] public section

namespace SmallGoldbach.Power10

/-- The certified binary Goldbach interval for this block. -/
theorem block0 : Covered 6 1258291206 :=
  SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join (power10Block00Part0)
    (power10Block00Part1)) (SmallGoldbach.join (power10Block00Part2) (SmallGoldbach.join
    (power10Block00Part3) (power10Block00Part4)))) (SmallGoldbach.join (SmallGoldbach.join
    (power10Block00Part5) (power10Block00Part6)) (SmallGoldbach.join (power10Block00Part7)
    (SmallGoldbach.join (power10Block00Part8) (power10Block00Part9))))

end SmallGoldbach.Power10
