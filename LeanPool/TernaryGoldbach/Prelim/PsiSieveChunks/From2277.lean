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

/-- Prime counts and logarithm checkpoints from `778775058` through `779187286`. -/
def gs2277 : List (ℕ × ℕ × ℕ) := [(13616, 20473250286, 20473250291), (13471, 0, 0), (13575, 0, 0),
  (13533, 0, 0), (13677, 0, 0), (13308, 0, 0), (13533, 0, 0), (13554, 0, 0), (13042, 0, 0), (12714,
  0, 0), (13165, 0, 0), (12428, 0, 0), (11834, 0, 0), (12326, 0, 0), (12407, 0, 0), (12776, 0, 0),
  (13206, 0, 0), (13287, 0, 0), (13206, 0, 0), (13800, 0, 0), (13329, 0, 0), (13472, 0, 0), (13513,
  0, 0), (13513, 0, 0), (13042, 0, 0), (13452, 0, 0), (13677, 0, 0), (13779, 0, 0), (13800, 0, 0),
  (14025, 0, 0), (14168, 0, 0)]

theorem chunk2277 : resEqT (outerT3 2 1 1 10 778775058 778732860982474222 778735250994050539
  20473232780 20473232828 gs2277)
    779187286 779145708901086258 779148099257798816 20473761972 20473762015 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
