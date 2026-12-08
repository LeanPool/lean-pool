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

/-- Prime counts and logarithm checkpoints from `857297862` through `857713690`. -/
def gs2467 : List (ℕ × ℕ × ℕ) := [(27040, 20569327518, 20569327523), (27360, 0, 0), (27014, 0, 0),
  (26656, 0, 0), (26948, 0, 0), (27850, 0, 0), (27258, 0, 0), (27672, 0, 0), (28602, 0, 0), (28346,
  0, 0), (28812, 0, 0), (28356, 0, 0), (28392, 0, 0), (28072, 0, 0), (27450, 0, 0)]

theorem chunk2467 : resEqT (outerT3 2 1 1 10 857297862 857269978936467036 857272485847634727
  20569295962 20569295997 gs2467)
    857713690 857686655746784578 857689163313457089 20569780891 20569780925 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
