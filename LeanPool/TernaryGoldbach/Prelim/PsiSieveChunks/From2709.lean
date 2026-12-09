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

/-- Prime counts and logarithm checkpoints from `956734447` through `957154332`. -/
def gs2709 : List (ℕ × ℕ × ℕ) := [(20122, 20679057455, 20679057460), (20576, 0, 0), (20659, 0, 0),
  (20700, 0, 0), (20784, 0, 0), (20638, 0, 0), (20287, 0, 0), (20762, 0, 0), (21508, 0, 0), (22375,
  0, 0), (21507, 0, 0), (21218, 0, 0), (21755, 0, 0), (22004, 0, 0), (21403, 0, 0), (20929, 0, 0),
  (20183, 0, 0), (20908, 0, 0), (20721, 0, 0), (20846, 0, 0)]

theorem chunk2709 : resEqT (outerT3 2 1 1 10 956734447 956692706930136292 956695335807397939
  20679036409 20679036441 gs2709)
    957154332 957113881104243664 957116510428925992 20679475186 20679475219 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
