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

/-- Prime counts and logarithm checkpoints from `805501396` through `805922188`. -/
def gs2342 : List (ℕ × ℕ × ℕ) := [(28176, 20507010470, 20507010475), (28340, 0, 0), (28756, 0, 0),
  (28401, 0, 0), (27707, 0, 0), (28140, 0, 0), (28114, 0, 0), (27752, 0, 0), (27214, 0, 0), (27306,
  0, 0), (27444, 0, 0), (28352, 0, 0), (28348, 0, 0), (28818, 0, 0), (27924, 0, 0)]

theorem chunk2342 : resEqT (outerT3 2 1 1 10 805501396 805472809768227318 805475236508471522
  20506975475 20506975511 gs2342)
    805922188 805894663767205833 805897091224185496 20507497737 20507497772 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
