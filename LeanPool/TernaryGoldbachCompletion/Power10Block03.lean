/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.Power10Block03.Part00
public import LeanPool.TernaryGoldbachCompletion.Power10Block03.Part01
public import LeanPool.TernaryGoldbachCompletion.Power10Block03.Part02
public import LeanPool.TernaryGoldbachCompletion.Power10Block03.Part03
public import LeanPool.TernaryGoldbachCompletion.Power10Block03.Part04
public import LeanPool.TernaryGoldbachCompletion.Power10Block03.Part05
public import LeanPool.TernaryGoldbachCompletion.Power10Block03.Part06
public import LeanPool.TernaryGoldbachCompletion.Power10Block03.Part07
public import LeanPool.TernaryGoldbachCompletion.Power10Block03.Part08
public import LeanPool.TernaryGoldbachCompletion.Power10Block03.Part09

/-! # Power10Block03

The consecutive finite Goldbach certificate intervals of this block. -/

@[expose] public section

namespace SmallGoldbach.Power10

/-- The certified binary Goldbach interval for this block. -/
theorem block3 : Covered 3774873606 5033164806 :=
  SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join (power10Block03Part0)
    (power10Block03Part1)) (SmallGoldbach.join (power10Block03Part2) (SmallGoldbach.join
    (power10Block03Part3) (power10Block03Part4)))) (SmallGoldbach.join (SmallGoldbach.join
    (power10Block03Part5) (power10Block03Part6)) (SmallGoldbach.join (power10Block03Part7)
    (SmallGoldbach.join (power10Block03Part8) (power10Block03Part9))))

end SmallGoldbach.Power10
