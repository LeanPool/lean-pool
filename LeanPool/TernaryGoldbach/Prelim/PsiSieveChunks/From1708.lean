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

/-- Prime counts and logarithm checkpoints from `545409038` through `545813716`. -/
def gs1708 : List (ℕ × ℕ × ℕ) := [(11185, 20117067104, 20117067109), (10945, 0, 0), (10823, 0, 0),
  (10803, 0, 0), (10522, 0, 0), (10904, 0, 0), (11568, 0, 0), (11226, 0, 0), (10884, 0, 0), (10984,
  0, 0), (10361, 0, 0), (10823, 0, 0), (10904, 0, 0), (10442, 0, 0), (10522, 0, 0), (10200, 0, 0),
  (10622, 0, 0), (11387, 0, 0), (12031, 0, 0), (11910, 0, 0), (12131, 0, 0), (12735, 0, 0), (12574,
  0, 0), (12936, 0, 0), (12493, 0, 0), (12212, 0, 0), (12051, 0, 0), (12232, 0, 0), (12675, 0, 0),
  (12735, 0, 0), (12332, 0, 0), (12112, 0, 0), (11990, 0, 0), (12172, 0, 0), (12252, 0, 0)]

theorem chunk1708 : resEqT (outerT3 2 1 1 10 545409038 545373515973793160 545375535347452946
  20117046572 20117046629 gs1708)
    545813716 545778600069516060 545780619872346045 20117788270 20117788321 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
