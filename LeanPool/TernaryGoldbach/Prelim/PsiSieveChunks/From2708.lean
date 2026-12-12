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

/-- Prime counts and logarithm checkpoints from `956318232` through `956734447`. -/
def gs2708 : List (ℕ × ℕ × ℕ) := [(20307, 20678622526, 20678622531), (20038, 0, 0), (20142, 0, 0),
  (20286, 0, 0), (20431, 0, 0), (20576, 0, 0), (19687, 0, 0), (19542, 0, 0), (19170, 0, 0), (19253,
  0, 0), (18673, 0, 0), (19315, 0, 0), (19707, 0, 0), (19460, 0, 0), (19501, 0, 0), (19356, 0, 0),
  (19521, 0, 0), (20101, 0, 0), (20224, 0, 0), (20990, 0, 0), (19935, 0, 0)]

theorem chunk2708 : resEqT (outerT3 2 1 1 10 956318232 956276690652592231 956279319112413988
  20678601278 20678601309 gs2708)
    956734447 956692706930136292 956695335807397939 20679036409 20679036441 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
