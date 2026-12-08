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

/-- Prime counts and logarithm checkpoints from `680752746` through `681163568`. -/
def gs2038 : List (ℕ × ℕ × ℕ) := [(21458, 20338741241, 20338741246), (21397, 0, 0), (22333, 0, 0),
  (22069, 0, 0), (21987, 0, 0), (22150, 0, 0), (21478, 0, 0), (21560, 0, 0), (21662, 0, 0), (21275,
  0, 0), (21601, 0, 0), (20747, 0, 0), (20889, 0, 0), (20503, 0, 0), (21133, 0, 0), (21946, 0, 0),
  (21764, 0, 0), (22354, 0, 0), (22516, 0, 0)]

theorem chunk2038 : resEqT (outerT3 2 1 1 10 680752746 680722022308830251 680724271615092235
  20338709705 20338709743 gs2038)
    681163568 681133886977507759 681136136927508066 20339313002 20339313043 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
