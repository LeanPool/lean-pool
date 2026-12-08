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

/-- Prime counts and logarithm checkpoints from `835377712` through `835801608`. -/
def gs2414 : List (ℕ × ℕ × ℕ) := [(24836, 20543424258, 20543424263), (26268, 0, 0), (25654, 0, 0),
  (26636, 0, 0), (26752, 0, 0), (26312, 0, 0), (26616, 0, 0), (26776, 0, 0), (26096, 0, 0), (27124,
  0, 0), (27338, 0, 0), (27268, 0, 0), (26742, 0, 0), (26712, 0, 0), (26280, 0, 0), (26486, 0, 0)]

theorem chunk2414 : resEqT (outerT3 2 1 1 10 835377712 835352024775990749 835354499006345131
  20543394514 20543394548 gs2414)
    835801608 835775531761581118 835778006646105129 20543901814 20543901850 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
