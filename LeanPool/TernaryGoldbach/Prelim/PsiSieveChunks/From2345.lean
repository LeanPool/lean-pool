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

/-- Prime counts and logarithm checkpoints from `806735646` through `807146146`. -/
def gs2345 : List (ℕ × ℕ × ℕ) := [(25702, 20508538453, 20508538458), (25902, 0, 0), (26150, 0, 0),
  (25362, 0, 0), (25210, 0, 0), (24818, 0, 0), (25552, 0, 0), (26160, 0, 0), (25994, 0, 0), (26670,
  0, 0), (26064, 0, 0), (25456, 0, 0), (25316, 0, 0), (24834, 0, 0), (25636, 0, 0), (25674, 0, 0)]

theorem chunk2345 : resEqT (outerT3 2 1 1 10 806735646 806710450924344263 806712879678873896
  20508506580 20508506614 gs2345)
    807146146 807120871931203157 807123301322517050 20509015290 20509015326 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
