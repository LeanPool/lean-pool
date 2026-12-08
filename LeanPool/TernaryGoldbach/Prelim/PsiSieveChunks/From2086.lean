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

/-- Prime counts and logarithm checkpoints from `700534822` through `700942018`. -/
def gs2086 : List (ℕ × ℕ × ℕ) := [(23874, 20367388709, 20367388714), (23742, 0, 0), (24584, 0, 0),
  (25114, 0, 0), (24516, 0, 0), (25424, 0, 0), (25614, 0, 0), (25768, 0, 0), (25970, 0, 0), (26548,
  0, 0), (26406, 0, 0), (26456, 0, 0), (25812, 0, 0), (25626, 0, 0), (25942, 0, 0), (25800, 0, 0)]

theorem chunk2086 : resEqT (outerT3 2 1 1 10 700534822 700510934031109384 700513215467000917
  20367354610 20367354653 gs2086)
    700942018 700916575702448520 700918857862837101 20367935708 20367935748 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
