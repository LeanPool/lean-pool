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

/-- Prime counts and logarithm checkpoints from `960040761` through `960467313`. -/
def gs2717 : List (ℕ × ℕ × ℕ) := [(27281, 20682514714, 20682514719), (27157, 0, 0), (27281, 0, 0),
  (27653, 0, 0), (28357, 0, 0), (27778, 0, 0), (28087, 0, 0), (28605, 0, 0), (28626, 0, 0), (28978,
  0, 0), (28812, 0, 0), (29370, 0, 0), (29433, 0, 0), (29515, 0, 0), (29619, 0, 0)]

theorem chunk2717 : resEqT (outerT3 2 1 1 10 960040761 960006073082258954 960008706053526822
  20682486286 20682486318 gs2717)
    960467313 960435797413588577 960438431001035059 20682930493 20682930524 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
