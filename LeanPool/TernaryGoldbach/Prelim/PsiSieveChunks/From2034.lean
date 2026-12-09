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

/-- Prime counts and logarithm checkpoints from `679104618` through `679514903`. -/
def gs2034 : List (ℕ × ℕ × ℕ) := [(23692, 20336320634, 20336320639), (24384, 0, 0), (23653, 0, 0),
  (24119, 0, 0), (24568, 0, 0), (24770, 0, 0), (23449, 0, 0), (23897, 0, 0), (23632, 0, 0), (24099,
  0, 0), (24934, 0, 0), (25259, 0, 0), (23713, 0, 0), (23246, 0, 0), (23531, 0, 0), (24405, 0, 0),
  (24934, 0, 0)]

theorem chunk2034 : resEqT (outerT3 2 1 1 10 679104618 679076191575783951 679078437990817731
  20336285728 20336285772 gs2034)
    679514903 679487173315211026 679489420448821971 20336889701 20336889745 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
