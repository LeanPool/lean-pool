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

/-- Prime counts and logarithm checkpoints from `675001462` through `675406889`. -/
def gs2024 : List (ℕ × ℕ × ℕ) := [(24516, 20330261732, 20330261737), (24092, 0, 0), (24306, 0, 0),
  (24252, 0, 0), (24382, 0, 0), (25836, 0, 0), (25524, 0, 0), (25680, 0, 0), (25512, 0, 0), (24944,
  0, 0), (26202, 0, 0), (26124, 0, 0), (26004, 0, 0), (25734, 0, 0), (26508, 0, 0), (25811, 0, 0)]

theorem chunk2024 : resEqT (outerT3 2 1 1 10 675001462 674977558638827476 674979797962398589
  20330225393 20330225433 gs2024)
    675406889 675380509281513698 675382749349839570 20330825844 20330825886 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
