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

/-- Prime counts and logarithm checkpoints from `708342070` through `708751366`. -/
def gs2105 : List (ℕ × ℕ × ℕ) := [(21852, 20378468531, 20378468536), (22058, 0, 0), (21646, 0, 0),
  (21596, 0, 0), (20944, 0, 0), (20756, 0, 0), (20494, 0, 0), (21194, 0, 0), (21252, 0, 0), (21168,
  0, 0), (21456, 0, 0), (21682, 0, 0), (21828, 0, 0), (22050, 0, 0), (22086, 0, 0), (21696, 0, 0),
  (21230, 0, 0), (21594, 0, 0), (22714, 0, 0)]

theorem chunk2105 : resEqT (outerT3 2 1 1 10 708342070 708320636838883493 708322930956068598
  20378437665 20378437704 gs2105)
    708751366 708729005814473347 708731300541532373 20379015319 20379015359 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
