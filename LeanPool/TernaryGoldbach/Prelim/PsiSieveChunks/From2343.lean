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

/-- Prime counts and logarithm checkpoints from `805922188` through `806330196`. -/
def gs2343 : List (ℕ × ℕ × ℕ) := [(28518, 20507533137, 20507533142), (28667, 0, 0), (27809, 0, 0),
  (27953, 0, 0), (28240, 0, 0), (27263, 0, 0), (26592, 0, 0), (27170, 0, 0), (26698, 0, 0), (26532,
  0, 0), (25938, 0, 0), (26160, 0, 0), (27174, 0, 0), (27056, 0, 0), (26238, 0, 0)]

theorem chunk2343 : resEqT (outerT3 2 1 1 10 805922188 805894663767205833 805897091224185496
  20507497737 20507497772 gs2343)
    806330196 806304367286609497 806306795418541175 20508003873 20508003907 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
