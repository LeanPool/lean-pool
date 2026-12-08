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

/-- Prime counts and logarithm checkpoints from `752485410` through `752902056`. -/
def gs2212 : List (ℕ × ℕ × ℕ) := [(19519, 20438918102, 20438918107), (19459, 0, 0), (19581, 0, 0),
  (19050, 0, 0), (19193, 0, 0), (19458, 0, 0), (18969, 0, 0), (18702, 0, 0), (19050, 0, 0), (19234,
  0, 0), (19275, 0, 0), (18845, 0, 0), (18192, 0, 0), (18212, 0, 0), (18028, 0, 0), (17578, 0, 0),
  (18785, 0, 0), (19070, 0, 0), (19091, 0, 0), (18682, 0, 0), (19480, 0, 0), (19193, 0, 0)]

theorem chunk2212 : resEqT (outerT3 2 1 1 10 752485410 752450066988210536 752452430691540222
  20438892145 20438892183 gs2212)
    752902056 752866065144889943 752868429361002247 20439445685 20439445724 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
