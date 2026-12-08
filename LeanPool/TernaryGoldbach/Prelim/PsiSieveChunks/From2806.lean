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

/-- Prime counts and logarithm checkpoints from `997005743` through `997431023`. -/
def gs2806 : List (ℕ × ℕ × ℕ) := [(30978, 20720298156, 20720298161), (30915, 0, 0), (31061, 0, 0),
  (30356, 0, 0), (30439, 0, 0), (30750, 0, 0), (30502, 0, 0), (30439, 0, 0), (30439, 0, 0), (29611,
  0, 0), (29942, 0, 0), (30564, 0, 0), (29942, 0, 0), (29342, 0, 0)]

theorem chunk2806 : resEqT (outerT3 2 1 1 10 997005743 996973570224773196 996976253797346449
  20720267073 20720267102 gs2806)
    997431023 997398174001375839 997400858198593337 20720693538 20720693567 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
