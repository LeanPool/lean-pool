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

/-- Prime counts and logarithm checkpoints from `922599251` through `923013567`. -/
def gs2626 : List (ℕ × ℕ × ℕ) := [(30284, 20642738339, 20642738344), (29541, 0, 0), (29334, 0, 0),
  (29747, 0, 0), (28818, 0, 0), (28612, 0, 0), (29748, 0, 0), (29871, 0, 0), (29149, 0, 0), (29582,
  0, 0), (30057, 0, 0), (30367, 0, 0), (29562, 0, 0), (29644, 0, 0)]

theorem chunk2626 : resEqT (outerT3 2 1 1 10 922599251 922568786692287185 922571375492942284
  20642705503 20642705534 gs2626)
    923013567 922982739057603285 922985328501749059 20643154475 20643154507 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
