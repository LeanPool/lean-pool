/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.Power10Block05.Part00
public import LeanPool.TernaryGoldbachCompletion.Power10Block05.Part01
public import LeanPool.TernaryGoldbachCompletion.Power10Block05.Part02
public import LeanPool.TernaryGoldbachCompletion.Power10Block05.Part03
public import LeanPool.TernaryGoldbachCompletion.Power10Block05.Part04
public import LeanPool.TernaryGoldbachCompletion.Power10Block05.Part05
public import LeanPool.TernaryGoldbachCompletion.Power10Block05.Part06
public import LeanPool.TernaryGoldbachCompletion.Power10Block05.Part07
public import LeanPool.TernaryGoldbachCompletion.Power10Block05.Part08
public import LeanPool.TernaryGoldbachCompletion.Power10Block05.Part09

/-! # Power10Block05

The consecutive finite Goldbach certificate intervals of this block. -/

@[expose] public section

namespace SmallGoldbach.Power10

/-- The certified binary Goldbach interval for this block. -/
theorem block5 : Covered 6291456006 7549747206 :=
  SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join (power10Block05Part0)
    (power10Block05Part1)) (SmallGoldbach.join (power10Block05Part2) (SmallGoldbach.join
    (power10Block05Part3) (power10Block05Part4)))) (SmallGoldbach.join (SmallGoldbach.join
    (power10Block05Part5) (power10Block05Part6)) (SmallGoldbach.join (power10Block05Part7)
    (SmallGoldbach.join (power10Block05Part8) (power10Block05Part9))))

end SmallGoldbach.Power10
