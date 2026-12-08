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

/-- Prime counts and logarithm checkpoints from `775110338` through `775521427`. -/
def gs2268 : List (ℕ × ℕ × ℕ) := [(17481, 20468538499, 20468538504), (18094, 0, 0), (18341, 0, 0),
  (18033, 0, 0), (18423, 0, 0), (18197, 0, 0), (18955, 0, 0), (18852, 0, 0), (18443, 0, 0), (19098,
  0, 0), (18934, 0, 0), (19160, 0, 0), (19691, 0, 0), (19876, 0, 0), (19815, 0, 0), (18811, 0, 0),
  (18648, 0, 0), (18648, 0, 0), (18586, 0, 0), (18505, 0, 0), (18443, 0, 0), (18055, 0, 0)]

theorem chunk2268 : resEqT (outerT3 2 1 1 10 775110338 775072137577161217 775074524204685189
  20468515928 20468515972 gs2268)
    775521427 775483355116745375 775485742229245074 20469046151 20469046189 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
