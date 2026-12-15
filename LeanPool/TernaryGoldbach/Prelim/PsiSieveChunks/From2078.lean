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

/-- Prime counts and logarithm checkpoints from `697182318` through `697601382`. -/
def gs2078 : List (ℕ × ℕ × ℕ) := [(20322, 20362586656, 20362586661), (20562, 0, 0), (20814, 0, 0),
  (21562, 0, 0), (21072, 0, 0), (20430, 0, 0), (21186, 0, 0), (21416, 0, 0), (22516, 0, 0), (22088,
  0, 0), (22744, 0, 0), (22290, 0, 0), (22832, 0, 0), (23464, 0, 0), (23240, 0, 0), (23656, 0, 0),
  (23274, 0, 0), (22964, 0, 0), (22632, 0, 0)]

theorem chunk2078 : resEqT (outerT3 2 1 1 10 697182318 697161674808416696 697163950551755770
  20362557489 20362557531 gs2078)
    697601382 697579113079504353 697581389473015026 20363158389 20363158430 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
