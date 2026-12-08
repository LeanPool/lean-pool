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

/-- Prime counts and logarithm checkpoints from `752902056` through `753309761`. -/
def gs2213 : List (ℕ × ℕ × ℕ) := [(18887, 20439470788, 20439470793), (18355, 0, 0), (18437, 0, 0),
  (18110, 0, 0), (18151, 0, 0), (17845, 0, 0), (17517, 0, 0), (17190, 0, 0), (17415, 0, 0), (16946,
  0, 0), (17190, 0, 0), (17497, 0, 0), (17211, 0, 0), (17333, 0, 0), (17579, 0, 0), (18356, 0, 0),
  (18314, 0, 0), (17947, 0, 0), (17089, 0, 0), (17435, 0, 0), (17988, 0, 0), (17743, 0, 0), (17170,
  0, 0)]

theorem chunk2213 : resEqT (outerT3 2 1 1 10 752902056 752866065144889943 752868429361002247
  20439445685 20439445724 gs2213)
    753309761 753271915927062587 753274280611184940 20439987052 20439987089 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
