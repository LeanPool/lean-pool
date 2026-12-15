/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.Power10Block06.Part00
public import LeanPool.TernaryGoldbachCompletion.Power10Block06.Part01
public import LeanPool.TernaryGoldbachCompletion.Power10Block06.Part02
public import LeanPool.TernaryGoldbachCompletion.Power10Block06.Part03
public import LeanPool.TernaryGoldbachCompletion.Power10Block06.Part04
public import LeanPool.TernaryGoldbachCompletion.Power10Block06.Part05
public import LeanPool.TernaryGoldbachCompletion.Power10Block06.Part06
public import LeanPool.TernaryGoldbachCompletion.Power10Block06.Part07
public import LeanPool.TernaryGoldbachCompletion.Power10Block06.Part08
public import LeanPool.TernaryGoldbachCompletion.Power10Block06.Part09

/-! # Power10Block06

The consecutive finite Goldbach certificate intervals of this block. -/

@[expose] public section

namespace SmallGoldbach.Power10

/-- The certified binary Goldbach interval for this block. -/
theorem block6 : Covered 7549747206 8808038406 :=
  SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join (power10Block06Part0)
    (power10Block06Part1)) (SmallGoldbach.join (power10Block06Part2) (SmallGoldbach.join
    (power10Block06Part3) (power10Block06Part4)))) (SmallGoldbach.join (SmallGoldbach.join
    (power10Block06Part5) (power10Block06Part6)) (SmallGoldbach.join (power10Block06Part7)
    (SmallGoldbach.join (power10Block06Part8) (power10Block06Part9))))

end SmallGoldbach.Power10
