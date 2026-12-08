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

/-- Prime counts and logarithm checkpoints from `721504667` through `721925470`. -/
def gs2137 : List (ℕ × ℕ × ℕ) := [(26881, 20396886658, 20396886663), (27078, 0, 0), (26999, 0, 0),
  (26762, 0, 0), (26163, 0, 0), (25962, 0, 0), (25914, 0, 0), (25800, 0, 0), (25890, 0, 0), (25992,
  0, 0), (26070, 0, 0), (26210, 0, 0), (26508, 0, 0), (26124, 0, 0), (25866, 0, 0), (26584, 0, 0)]

theorem chunk2137 : resEqT (outerT3 2 1 1 10 721504667 721477952376575886 721480268439577577
  20396849383 20396849425 gs2137)
    721925470 721899254932770417 721901571749062047 20397432445 20397432483 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
