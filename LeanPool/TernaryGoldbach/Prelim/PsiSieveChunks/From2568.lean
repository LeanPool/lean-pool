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

/-- Prime counts and logarithm checkpoints from `898811182` through `899222790`. -/
def gs2568 : List (ℕ × ℕ × ℕ) := [(14309, 20616599457, 20616599462), (14164, 0, 0), (14061, 0, 0),
  (13896, 0, 0), (13525, 0, 0), (13669, 0, 0), (13133, 0, 0), (13381, 0, 0), (14041, 0, 0), (14370,
  0, 0), (14143, 0, 0), (14226, 0, 0), (14680, 0, 0), (14164, 0, 0), (14371, 0, 0), (15030, 0, 0),
  (14865, 0, 0), (14783, 0, 0), (14494, 0, 0), (14576, 0, 0), (14330, 0, 0), (13731, 0, 0), (14226,
  0, 0), (14144, 0, 0), (13855, 0, 0), (14247, 0, 0), (14453, 0, 0), (14329, 0, 0), (14412, 0, 0)]

theorem chunk2568 : resEqT (outerT3 2 1 1 10 898811182 898765530963472177 898768092831373115
  20616583521 20616583556 gs2568)
    899222790 899177001150034433 899179563333647332 20617041362 20617041401 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
