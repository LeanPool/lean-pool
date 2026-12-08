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

/-- Prime counts and logarithm checkpoints from `972224121` through `972642696`. -/
def gs2746 : List (ℕ × ℕ × ℕ) := [(30360, 20695128137, 20695128142), (29306, 0, 0), (29305, 0, 0),
  (29160, 0, 0), (28250, 0, 0), (29016, 0, 0), (29698, 0, 0), (29761, 0, 0), (30506, 0, 0), (30734,
  0, 0), (30919, 0, 0), (30900, 0, 0), (30837, 0, 0), (29823, 0, 0)]

theorem chunk2746 : resEqT (outerT3 2 1 1 10 972224121 972192120929942586 972194771927279727
  20695096899 20695096930 gs2746)
    972642696 972609958973726023 972612610592497380 20695527338 20695527368 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
