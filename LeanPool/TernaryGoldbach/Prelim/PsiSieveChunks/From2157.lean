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

/-- Prime counts and logarithm checkpoints from `729785312` through `730188333`. -/
def gs2157 : List (ℕ × ℕ × ℕ) := [(25083, 20408295323, 20408295328), (25980, 0, 0), (25716, 0, 0),
  (25736, 0, 0), (26246, 0, 0), (25817, 0, 0), (24757, 0, 0), (24981, 0, 0), (24633, 0, 0), (24920,
  0, 0), (24757, 0, 0), (24838, 0, 0), (24675, 0, 0), (25083, 0, 0), (24838, 0, 0), (24961, 0, 0)]

theorem chunk2157 : resEqT (outerT3 2 1 1 10 729785312 729756366023704457 729758695646678090
  20408260936 20408260974 gs2157)
    730188333 730159373060314060 730161703365247525 20408813033 20408813068 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
