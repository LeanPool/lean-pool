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

/-- Prime counts and logarithm checkpoints from `212567812` through `212971391`. -/
def gs885 : List (ℕ × ℕ × ℕ) := [(11908, 19174827626, 19174827631), (11563, 0, 0), (11736, 0, 0),
  (11697, 0, 0), (11640, 0, 0), (11794, 0, 0), (11697, 0, 0), (11698, 0, 0), (11583, 0, 0), (12311,
  0, 0), (12196, 0, 0), (11928, 0, 0), (11391, 0, 0), (11103, 0, 0), (11180, 0, 0), (11813, 0, 0),
  (11430, 0, 0), (10854, 0, 0), (10816, 0, 0), (11027, 0, 0), (11026, 0, 0), (10912, 0, 0), (10682,
  0, 0), (10816, 0, 0), (10605, 0, 0), (10030, 0, 0), (9915, 0, 0), (9914, 0, 0), (10126, 0, 0),
  (10605, 0, 0), (10759, 0, 0), (10970, 0, 0), (11429, 0, 0), (11219, 0, 0), (11373, 0, 0), (11833,
  0, 0)]

theorem chunk885 : resEqT (outerT3 2 1 1 10 212567812 212550560936265413 212551849064541570
  19174771543 19174771679 gs885)
    212971391 212953940889445300 212955230130501560 19176668332 19176668468 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
