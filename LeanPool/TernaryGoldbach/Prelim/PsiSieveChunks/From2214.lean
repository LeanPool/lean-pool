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

/-- Prime counts and logarithm checkpoints from `753309761` through `753711017`. -/
def gs2214 : List (ℕ × ℕ × ℕ) := [(17047, 20440009697, 20440009702), (17314, 0, 0), (17109, 0, 0),
  (17374, 0, 0), (17171, 0, 0), (17517, 0, 0), (17477, 0, 0), (16925, 0, 0), (17212, 0, 0), (17476,
  0, 0), (17580, 0, 0), (17109, 0, 0), (16905, 0, 0), (17129, 0, 0), (17252, 0, 0), (16169, 0, 0),
  (16230, 0, 0), (15985, 0, 0), (16496, 0, 0), (16374, 0, 0), (16496, 0, 0), (15617, 0, 0), (14779,
  0, 0), (14513, 0, 0)]

theorem chunk2214 : resEqT (outerT3 2 1 1 10 753309761 753271915927062587 753274280611184940
  20439987052 20439987089 gs2214)
    753711017 753671032077679721 753673397196447487 20440519567 20440519606 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
