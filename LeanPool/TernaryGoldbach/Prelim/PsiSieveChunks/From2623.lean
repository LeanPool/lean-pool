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

/-- Prime counts and logarithm checkpoints from `921361782` through `921773536`. -/
def gs2623 : List (ℕ × ℕ × ℕ) := [(29676, 20641395537, 20641395542), (29130, 0, 0), (29244, 0, 0),
  (29610, 0, 0), (29896, 0, 0), (29610, 0, 0), (29828, 0, 0), (29650, 0, 0), (29552, 0, 0), (29250,
  0, 0), (29584, 0, 0), (28466, 0, 0), (29652, 0, 0), (28606, 0, 0)]

theorem chunk2623 : resEqT (outerT3 2 1 1 10 921361782 921332804590487936 921335391476199478
  20641363314 20641363347 gs2623)
    921773536 921745367674999470 921747955198934250 20641810113 20641810145 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
