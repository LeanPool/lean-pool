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

/-- Prime counts and logarithm checkpoints from `723176070` through `723593580`. -/
def gs2141 : List (ℕ × ℕ × ℕ) := [(23200, 20399195355, 20399195360), (23022, 0, 0), (22980, 0, 0),
  (22418, 0, 0), (22516, 0, 0), (22154, 0, 0), (22176, 0, 0), (22674, 0, 0), (23422, 0, 0), (23474,
  0, 0), (23662, 0, 0), (23954, 0, 0), (23548, 0, 0), (24020, 0, 0), (23790, 0, 0), (23628, 0, 0),
  (23422, 0, 0), (23450, 0, 0)]

theorem chunk2141 : resEqT (outerT3 2 1 1 10 723176070 723153096465834516 723155415414607301
  20399163259 20399163298 gs2141)
    723593580 723570489317104189 723572808922718975 20399740419 20399740457 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
