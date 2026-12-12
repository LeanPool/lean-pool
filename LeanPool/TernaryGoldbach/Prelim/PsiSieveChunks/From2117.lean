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

/-- Prime counts and logarithm checkpoints from `713244792` through `713661832`. -/
def gs2117 : List (ℕ × ℕ × ℕ) := [(20616, 20385364148, 20385364153), (21454, 0, 0), (21998, 0, 0),
  (22476, 0, 0), (22672, 0, 0), (22862, 0, 0), (22098, 0, 0), (21358, 0, 0), (21806, 0, 0), (22000,
  0, 0), (22224, 0, 0), (21390, 0, 0), (21096, 0, 0), (21926, 0, 0), (21934, 0, 0), (21980, 0, 0),
  (21898, 0, 0), (22790, 0, 0), (22462, 0, 0)]

theorem chunk2117 : resEqT (outerT3 2 1 1 10 713244792 713223762008148334 713226063764422321
  20385335227 20385335268 gs2117)
    713661832 713639730424102519 713642032808828841 20385919763 20385919803 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
