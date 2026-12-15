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

/-- Prime counts and logarithm checkpoints from `706698240` through `707102068`. -/
def gs2101 : List (ℕ × ℕ × ℕ) := [(23818, 20376148015, 20376148020), (23262, 0, 0), (23438, 0, 0),
  (22632, 0, 0), (23248, 0, 0), (23478, 0, 0), (23814, 0, 0), (24336, 0, 0), (23712, 0, 0), (24222,
  0, 0), (24218, 0, 0), (24790, 0, 0), (24080, 0, 0), (23614, 0, 0), (24164, 0, 0), (23694, 0, 0),
  (23308, 0, 0)]

theorem chunk2101 : resEqT (outerT3 2 1 1 10 706698240 706674928511575598 706677219982937203
  20376114297 20376114334 gs2101)
    707102068 707079114455886631 707081406594376078 20376685562 20376685599 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
