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

/-- Prime counts and logarithm checkpoints from `360520368` through `360906243`. -/
def gs1252 : List (ℕ × ℕ × ℕ) := [(8769, 19703083333, 19703083338), (8492, 0, 0), (8690, 0, 0),
  (9221, 0, 0), (9202, 0, 0), (9478, 0, 0), (9596, 0, 0), (9655, 0, 0), (9812, 0, 0), (10109, 0, 0),
  (9950, 0, 0), (10050, 0, 0), (9852, 0, 0), (9675, 0, 0), (9635, 0, 0), (9793, 0, 0), (9616, 0, 0),
  (9458, 0, 0), (9557, 0, 0), (9498, 0, 0), (9143, 0, 0), (8748, 0, 0), (9183, 0, 0), (9064, 0, 0),
  (9163, 0, 0), (9261, 0, 0), (9320, 0, 0), (9360, 0, 0), (9833, 0, 0), (10088, 0, 0), (9991, 0, 0),
  (9852, 0, 0), (9557, 0, 0), (9734, 0, 0), (10129, 0, 0), (10424, 0, 0), (10483, 0, 0), (10660, 0,
  0), (10661, 0, 0), (11113, 0, 0)]

theorem chunk1252 : resEqT (outerT3 2 1 1 10 360520368 360491162407910161 360492830015391832
  19703058974 19703059048 gs1252)
    360906243 360878928874357921 360880597010536468 19704128730 19704128805 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
