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

/-- Prime counts and logarithm checkpoints from `704249548` through `704659758`. -/
def gs2095 : List (ℕ × ℕ × ℕ) := [(22518, 20372675294, 20372675299), (22610, 0, 0), (23376, 0, 0),
  (22888, 0, 0), (23372, 0, 0), (23344, 0, 0), (23846, 0, 0), (22914, 0, 0), (22044, 0, 0), (21030,
  0, 0), (20400, 0, 0), (20556, 0, 0), (20104, 0, 0), (20378, 0, 0), (20322, 0, 0), (19662, 0, 0),
  (19968, 0, 0), (19936, 0, 0), (20942, 0, 0)]

theorem chunk2095 : resEqT (outerT3 2 1 1 10 704249548 704227417350832237 704229704873390425
  20372643303 20372643344 gs2095)
    704659758 704639174419106817 704641462563962752 20373225611 20373225651 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
