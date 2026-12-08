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

/-- Prime counts and logarithm checkpoints from `794375207` through `794780845`. -/
def gs2315 : List (ℕ × ℕ × ℕ) := [(26662, 20493100021, 20493100026), (25802, 0, 0), (26396, 0, 0),
  (26191, 0, 0), (26191, 0, 0), (25700, 0, 0), (26109, 0, 0), (25433, 0, 0), (25085, 0, 0), (25023,
  0, 0), (24368, 0, 0), (24162, 0, 0), (24634, 0, 0), (24839, 0, 0), (24757, 0, 0), (24286, 0, 0)]

theorem chunk2315 : resEqT (outerT3 2 1 1 10 794375207 794345500446274276 794347909891745906
  20493066445 20493066480 gs2315)
    794780845 794748747228008854 794751157302194879 20493576949 20493576984 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
