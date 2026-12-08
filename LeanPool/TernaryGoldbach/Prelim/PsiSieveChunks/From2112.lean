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

/-- Prime counts and logarithm checkpoints from `711193558` through `711616662`. -/
def gs2112 : List (ℕ × ℕ × ℕ) := [(23784, 20382488624, 20382488629), (24260, 0, 0), (24378, 0, 0),
  (23958, 0, 0), (23032, 0, 0), (22470, 0, 0), (23106, 0, 0), (22724, 0, 0), (23716, 0, 0), (23792,
  0, 0), (24108, 0, 0), (23784, 0, 0), (22596, 0, 0), (23596, 0, 0), (23276, 0, 0), (23604, 0, 0),
  (23290, 0, 0), (23630, 0, 0)]

theorem chunk2112 : resEqT (outerT3 2 1 1 10 711193558 711170412216887797 711172710774397017
  20382455164 20382455204 gs2112)
    711616662 711593394753818361 711595693997600639 20383049909 20383049948 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
