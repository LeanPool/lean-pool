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

/-- Prime counts and logarithm checkpoints from `744275694` through `744698143`. -/
def gs2192 : List (ℕ × ℕ × ℕ) := [(26680, 20427957924, 20427957929), (26945, 0, 0), (26925, 0, 0),
  (26783, 0, 0), (26945, 0, 0), (26455, 0, 0), (26640, 0, 0), (26312, 0, 0), (26578, 0, 0), (26149,
  0, 0), (25679, 0, 0), (25557, 0, 0), (25557, 0, 0), (25720, 0, 0), (26292, 0, 0), (27232, 0, 0)]

theorem chunk2192 : resEqT (outerT3 2 1 1 10 744275694 744247811643647723 744250164295124924
  20427922061 20427922101 gs2192)
    744698143 744670777292103906 744673130678556749 20428489497 20428489537 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
