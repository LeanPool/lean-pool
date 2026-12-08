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

/-- Prime counts and logarithm checkpoints from `808779730` through `809204250`. -/
def gs2350 : List (ℕ × ℕ × ℕ) := [(26888, 20511070406, 20511070411), (26944, 0, 0), (27258, 0, 0),
  (27228, 0, 0), (26502, 0, 0), (26138, 0, 0), (26482, 0, 0), (26646, 0, 0), (26634, 0, 0), (27168,
  0, 0), (26334, 0, 0), (26030, 0, 0), (25770, 0, 0), (25900, 0, 0), (26036, 0, 0), (26562, 0, 0)]

theorem chunk2350 : resEqT (outerT3 2 1 1 10 808779730 808753489277297356 808755921270989864
  20511037146 20511037179 gs2350)
    809204250 809178093348397285 809180526021568035 20511561899 20511561934 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
