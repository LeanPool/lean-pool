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

/-- Prime counts and logarithm checkpoints from `922181088` through `922599251`. -/
def gs2625 : List (ℕ × ℕ × ℕ) := [(30004, 20642284703, 20642284708), (29784, 0, 0), (29436, 0, 0),
  (28994, 0, 0), (29094, 0, 0), (29212, 0, 0), (29504, 0, 0), (30402, 0, 0), (30214, 0, 0), (29946,
  0, 0), (30212, 0, 0), (30270, 0, 0), (30910, 0, 0), (30181, 0, 0)]

theorem chunk2625 : resEqT (outerT3 2 1 1 10 922181088 922151685102245283 922154273248097844
  20642252156 20642252187 gs2625)
    922599251 922568786692287185 922571375492942284 20642705503 20642705534 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
