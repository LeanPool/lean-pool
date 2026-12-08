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

/-- Prime counts and logarithm checkpoints from `899222790` through `899625004`. -/
def gs2569 : List (ℕ × ℕ × ℕ) := [(14185, 20617057154, 20617057159), (14144, 0, 0), (14267, 0, 0),
  (14103, 0, 0), (14288, 0, 0), (14391, 0, 0), (14309, 0, 0), (14679, 0, 0), (14742, 0, 0), (15093,
  0, 0), (14411, 0, 0), (14660, 0, 0), (14700, 0, 0), (14825, 0, 0), (14989, 0, 0), (15154, 0, 0),
  (14680, 0, 0), (14247, 0, 0), (14144, 0, 0), (14226, 0, 0), (13732, 0, 0), (13670, 0, 0), (13855,
  0, 0), (13979, 0, 0), (14289, 0, 0), (14618, 0, 0), (13938, 0, 0), (13896, 0, 0)]

theorem chunk2569 : resEqT (outerT3 2 1 1 10 899222790 899177001150034433 899179563333647332
  20617041362 20617041401 gs2569)
    899625004 899578934568200654 899581497063792255 20617488554 20617488594 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
