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

/-- Prime counts and logarithm checkpoints from `850263202` through `850675002`. -/
def gs2450 : List (ℕ × ℕ × ℕ) := [(23826, 20561084528, 20561084533), (24302, 0, 0), (25722, 0, 0),
  (25384, 0, 0), (26304, 0, 0), (26492, 0, 0), (26064, 0, 0), (26176, 0, 0), (26060, 0, 0), (25558,
  0, 0), (26316, 0, 0), (25304, 0, 0), (25342, 0, 0), (25616, 0, 0), (26242, 0, 0), (27092, 0, 0)]

theorem chunk2450 : resEqT (outerT3 2 1 1 10 850263202 850238851542942644 850241347952266149
  20561056491 20561056526 gs2450)
    850675002 850648329497917588 850650826510630038 20561540696 20561540729 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
