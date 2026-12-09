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

/-- Prime counts and logarithm checkpoints from `676220419` through `676640215`. -/
def gs2027 : List (ℕ × ℕ × ℕ) := [(25334, 20332067105, 20332067110), (25193, 0, 0), (24602, 0, 0),
  (24908, 0, 0), (24928, 0, 0), (24746, 0, 0), (24237, 0, 0), (23952, 0, 0), (24583, 0, 0), (24176,
  0, 0), (25070, 0, 0), (25112, 0, 0), (24684, 0, 0), (24624, 0, 0), (25030, 0, 0), (24359, 0, 0),
  (24258, 0, 0)]

theorem chunk2027 : resEqT (outerT3 2 1 1 10 676220419 676193745310924366 676195986885286627
  20332029624 20332029668 gs2027)
    676640215 676612835135526056 676615077462900268 20332650227 20332650268 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
