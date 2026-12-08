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

/-- Prime counts and logarithm checkpoints from `945321333` through `945737977`. -/
def gs2681 : List (ℕ × ℕ × ℕ) := [(19903, 20667056514, 20667056519), (18911, 0, 0), (19076, 0, 0),
  (18456, 0, 0), (18147, 0, 0), (17588, 0, 0), (17836, 0, 0), (17795, 0, 0), (18477, 0, 0), (18705,
  0, 0), (19304, 0, 0), (19737, 0, 0), (18974, 0, 0), (18787, 0, 0), (19552, 0, 0), (19345, 0, 0),
  (19283, 0, 0), (19387, 0, 0), (19221, 0, 0), (19221, 0, 0), (19759, 0, 0), (19180, 0, 0)]

theorem chunk2681 : resEqT (outerT3 2 1 1 10 945321333 945279744205028047 945282360975543480
  20667035447 20667035479 gs2681)
    945737977 945695424529720630 945698041703766170 20667476095 20667476126 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
