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

/-- Prime counts and logarithm checkpoints from `373491167` through `373866225`. -/
def gs1285 : List (ℕ × ℕ × ℕ) := [(8903, 19738428747, 19738428752), (8231, 0, 0), (8468, 0, 0),
  (8705, 0, 0), (9159, 0, 0), (9021, 0, 0), (9002, 0, 0), (9040, 0, 0), (9080, 0, 0), (9456, 0, 0),
  (9218, 0, 0), (8587, 0, 0), (9120, 0, 0), (9060, 0, 0), (8686, 0, 0), (8606, 0, 0), (8824, 0, 0),
  (8843, 0, 0), (9475, 0, 0), (9278, 0, 0), (9396, 0, 0), (9298, 0, 0), (9593, 0, 0), (9535, 0, 0),
  (9850, 0, 0), (9791, 0, 0), (10008, 0, 0), (9712, 0, 0), (10127, 0, 0), (10541, 0, 0), (10226, 0,
  0), (10363, 0, 0), (10226, 0, 0), (10561, 0, 0), (10265, 0, 0), (9988, 0, 0), (9791, 0, 0), (9417,
  0, 0), (9238, 0, 0), (8370, 0, 0)]

theorem chunk1285 : resEqT (outerT3 2 1 1 10 373491167 373461418201347392 373463107242973829
  19738404881 19738404945 gs1285)
    373866225 373835628111506357 373837317631379973 19739408569 19739408640 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
