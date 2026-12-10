/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.Power10Block07.Part00
public import LeanPool.TernaryGoldbachCompletion.Power10Block07.Part01
public import LeanPool.TernaryGoldbachCompletion.Power10Block07.Part02
public import LeanPool.TernaryGoldbachCompletion.Power10Block07.Part03
public import LeanPool.TernaryGoldbachCompletion.Power10Block07.Part04
public import LeanPool.TernaryGoldbachCompletion.Power10Block07.Part05
public import LeanPool.TernaryGoldbachCompletion.Power10Block07.Part06
public import LeanPool.TernaryGoldbachCompletion.Power10Block07.Part07
public import LeanPool.TernaryGoldbachCompletion.Power10Block07.Part08
public import LeanPool.TernaryGoldbachCompletion.Power10Block07.Part09

/-! # Power10Block07

The consecutive finite Goldbach certificate intervals of this block. -/

@[expose] public section

namespace SmallGoldbach.Power10

/-- The certified binary Goldbach interval for this block. -/
theorem block7 : Covered 8808038406 10000000002 :=
  SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join (power10Block07Part0)
    (power10Block07Part1)) (SmallGoldbach.join (power10Block07Part2) (SmallGoldbach.join
    (power10Block07Part3) (power10Block07Part4)))) (SmallGoldbach.join (SmallGoldbach.join
    (power10Block07Part5) (power10Block07Part6)) (SmallGoldbach.join (power10Block07Part7)
    (SmallGoldbach.join (power10Block07Part8) (power10Block07Part9))))

end SmallGoldbach.Power10
