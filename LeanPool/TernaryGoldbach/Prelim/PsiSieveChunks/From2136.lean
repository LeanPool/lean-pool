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

/-- Prime counts and logarithm checkpoints from `721080090` through `721504667`. -/
def gs2136 : List (ℕ × ℕ × ℕ) := [(26188, 20396297085, 20396297090), (25908, 0, 0), (26324, 0, 0),
  (26578, 0, 0), (26300, 0, 0), (26298, 0, 0), (26460, 0, 0), (26650, 0, 0), (26570, 0, 0), (26796,
  0, 0), (27269, 0, 0), (26639, 0, 0), (26741, 0, 0), (26659, 0, 0), (26232, 0, 0), (26965, 0, 0)]

theorem chunk2136 : resEqT (outerT3 2 1 1 10 721080090 721054459078934472 721056774377553082
  20396260752 20396260788 gs2136)
    721504667 721477952376575886 721480268439577577 20396849383 20396849425 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
