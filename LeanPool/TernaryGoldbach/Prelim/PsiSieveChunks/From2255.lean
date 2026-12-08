/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChecker

/-!
# Kernel replay of a segment of the prime-counting sieve
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

/-- Prime counts and logarithm checkpoints from `769821689` through `770223595`. -/
def gs2255 : List (ℕ × ℕ × ℕ) := [(15121, 20461689113, 20461689118), (15142, 0, 0), (15490, 0, 0),
  (16207, 0, 0), (15776, 0, 0), (15593, 0, 0), (15551, 0, 0), (15961, 0, 0), (15552, 0, 0), (15203,
  0, 0), (14877, 0, 0), (14814, 0, 0), (14897, 0, 0), (14754, 0, 0), (15060, 0, 0), (15102, 0, 0),
  (15817, 0, 0), (15614, 0, 0), (15285, 0, 0), (15757, 0, 0), (16042, 0, 0), (15879, 0, 0), (15695,
  0, 0), (15614, 0, 0), (15531, 0, 0), (15572, 0, 0)]

theorem chunk2255 : resEqT (outerT3 2 1 1 10 769821689 769781319453048368 769783700581241495
  20461669452 20461669492 gs2255)
    770223595 770183703115185633 770186084638778741 20462191393 20462191435 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
