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

/-- Prime counts and logarithm checkpoints from `705071796` through `705474988`. -/
def gs2097 : List (ℕ × ℕ × ℕ) := [(22812, 20373842545, 20373842550), (23004, 0, 0), (22696, 0, 0),
  (22988, 0, 0), (22846, 0, 0), (22524, 0, 0), (22952, 0, 0), (23314, 0, 0), (22946, 0, 0), (23904,
  0, 0), (24778, 0, 0), (25010, 0, 0), (24690, 0, 0), (25006, 0, 0), (24996, 0, 0), (24614, 0, 0),
  (24112, 0, 0)]

theorem chunk2097 : resEqT (outerT3 2 1 1 10 705071796 705048905933758763 705051194734433973
  20373810175 20373810214 gs2097)
    705474988 705451232877272610 705453522343337299 20374381856 20374381896 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
