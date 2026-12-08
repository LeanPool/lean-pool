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

/-- Prime counts and logarithm checkpoints from `709963398` through `710376112`. -/
def gs2109 : List (ℕ × ℕ × ℕ) := [(21754, 20380754613, 20380754618), (21930, 0, 0), (22386, 0, 0),
  (22418, 0, 0), (22486, 0, 0), (22328, 0, 0), (22902, 0, 0), (23388, 0, 0), (23412, 0, 0), (23316,
  0, 0), (23658, 0, 0), (23250, 0, 0), (23230, 0, 0), (22880, 0, 0), (23130, 0, 0), (23460, 0, 0),
  (23230, 0, 0), (23556, 0, 0)]

theorem chunk2109 : resEqT (outerT3 2 1 1 10 709963398 709942891086062136 709945187634828634
  20380723953 20380723994 gs2109)
    710376112 710352916030895354 710355213230073787 20381305104 20381305144 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
