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

/-- Prime counts and logarithm checkpoints from `779588140` through `779997993`. -/
def gs2279 : List (ℕ × ℕ × ℕ) := [(11466, 20474291018, 20474291023), (11405, 0, 0), (11834, 0, 0),
  (12019, 0, 0), (12081, 0, 0), (12162, 0, 0), (12305, 0, 0), (12244, 0, 0), (12183, 0, 0), (11630,
  0, 0), (11998, 0, 0), (12122, 0, 0), (12571, 0, 0), (12552, 0, 0), (12858, 0, 0), (12592, 0, 0),
  (12695, 0, 0), (12347, 0, 0), (12060, 0, 0), (12346, 0, 0), (12756, 0, 0), (13002, 0, 0), (13268,
  0, 0), (13022, 0, 0), (13453, 0, 0), (14087, 0, 0), (14251, 0, 0), (14578, 0, 0), (14579, 0, 0),
  (14619, 0, 0), (14394, 0, 0), (14374, 0, 0)]

theorem chunk2279 : resEqT (outerT3 2 1 1 10 779588140 779543764632938526 779546155303758452
  20474276293 20474276333 gs2279)
    779997993 779955814557834207 779958205561428471 20474801887 20474801928 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
