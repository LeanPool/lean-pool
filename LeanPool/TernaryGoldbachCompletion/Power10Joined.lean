/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.Power10Block00
public import LeanPool.TernaryGoldbachCompletion.Power10Block01
public import LeanPool.TernaryGoldbachCompletion.Power10Block02
public import LeanPool.TernaryGoldbachCompletion.Power10Block03
public import LeanPool.TernaryGoldbachCompletion.Power10Block04
public import LeanPool.TernaryGoldbachCompletion.Power10Block05
public import LeanPool.TernaryGoldbachCompletion.Power10Block06
public import LeanPool.TernaryGoldbachCompletion.Power10Block07

/-! # Power10Joined

Part of the certified ternary Goldbach development. -/

@[expose] public section

namespace SmallGoldbach.Power10
open SmallGoldbach
theorem binaryGoldbachUpTo : ∀ n : Nat, Even n → 4 ≤ n → n ≤ 10 ^ 10 →
    ∃ p q : Nat, p.Prime ∧ q.Prime ∧ p + q = n :=
  prefix_of_covered (SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join block0 block1)
    (SmallGoldbach.join block2 block3)) (SmallGoldbach.join (SmallGoldbach.join block4 block5)
    (SmallGoldbach.join block6 block7))) (by decide)
end SmallGoldbach.Power10
