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

/-- Prime counts and logarithm checkpoints from `968417050` through `968821040`. -/
def gs2737 : List (ℕ × ℕ × ℕ) := [(29009, 20691203341, 20691203346), (29093, 0, 0), (29196, 0, 0),
  (29197, 0, 0), (29217, 0, 0), (29299, 0, 0), (29445, 0, 0), (29755, 0, 0), (28824, 0, 0), (27562,
  0, 0), (27541, 0, 0), (28576, 0, 0), (28783, 0, 0), (28493, 0, 0)]

theorem chunk2737 : resEqT (outerT3 2 1 1 10 968417050 968383821152470388 968386466456377311
  20691173374 20691173405 gs2737)
    968821040 968787406265641957 968790052151123423 20691590452 20691590481 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
