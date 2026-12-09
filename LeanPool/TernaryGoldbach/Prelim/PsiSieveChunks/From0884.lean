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

/-- Prime counts and logarithm checkpoints from `212157485` through `212567812`. -/
def gs884 : List (ℕ × ℕ × ℕ) := [(11351, 19172892909, 19172892914), (11217, 0, 0), (10603, 0, 0),
  (10814, 0, 0), (10527, 0, 0), (10489, 0, 0), (10335, 0, 0), (10737, 0, 0), (11754, 0, 0), (11486,
  0, 0), (11255, 0, 0), (11217, 0, 0), (11103, 0, 0), (11543, 0, 0), (11754, 0, 0), (11984, 0, 0),
  (11927, 0, 0), (11946, 0, 0), (11812, 0, 0), (11697, 0, 0), (11639, 0, 0), (11313, 0, 0), (11218,
  0, 0), (11390, 0, 0), (11294, 0, 0), (10796, 0, 0), (10834, 0, 0), (11314, 0, 0), (11141, 0, 0),
  (11237, 0, 0), (11927, 0, 0), (11812, 0, 0), (11985, 0, 0), (12580, 0, 0), (12157, 0, 0), (12139,
  0, 0)]

theorem chunk884 : resEqT (outerT3 2 1 1 10 212157485 212139705181910920 212140992156636482
  19172839340 19172839484 gs884)
    212567812 212550560936265413 212551849064541570 19174771543 19174771679 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
