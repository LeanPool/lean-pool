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

/-- Prime counts and logarithm checkpoints from `524278168` through `524685144`. -/
def gs1656 : List (ℕ × ℕ × ℕ) := [(11946, 20077555739, 20077555744), (11485, 0, 0), (11344, 0, 0),
  (10943, 0, 0), (10722, 0, 0), (10120, 0, 0), (10139, 0, 0), (10582, 0, 0), (10581, 0, 0), (10842,
  0, 0), (10602, 0, 0), (10401, 0, 0), (10762, 0, 0), (10822, 0, 0), (11064, 0, 0), (11585, 0, 0),
  (11887, 0, 0), (12147, 0, 0), (12469, 0, 0), (12690, 0, 0), (13051, 0, 0), (12429, 0, 0), (11967,
  0, 0), (12248, 0, 0), (12288, 0, 0), (12088, 0, 0), (11947, 0, 0), (11967, 0, 0), (12007, 0, 0),
  (12710, 0, 0), (13152, 0, 0), (12308, 0, 0), (11827, 0, 0), (11947, 0, 0), (11907, 0, 0)]

theorem chunk1656 : resEqT (outerT3 2 1 1 10 524278168 524244320430127835 524246311906168404
  20077532930 20077532986 gs1656)
    524685144 524651058733563589 524653050661379048 20078308887 20078308943 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
