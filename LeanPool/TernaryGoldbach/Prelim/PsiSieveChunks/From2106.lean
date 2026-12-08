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

/-- Prime counts and logarithm checkpoints from `708751366` through `709156756`. -/
def gs2106 : List (ℕ × ℕ × ℕ) := [(22830, 20379047549, 20379047554), (22404, 0, 0), (21518, 0, 0),
  (22150, 0, 0), (22968, 0, 0), (22910, 0, 0), (23074, 0, 0), (23306, 0, 0), (23164, 0, 0), (23522,
  0, 0), (22698, 0, 0), (22422, 0, 0), (21996, 0, 0), (22060, 0, 0), (21854, 0, 0), (21598, 0, 0),
  (22320, 0, 0), (22596, 0, 0)]

theorem chunk2106 : resEqT (outerT3 2 1 1 10 708751366 708729005814473347 708731300541532373
  20379015319 20379015359 gs2106)
    709156756 709134512831431338 709136808191306426 20379587136 20379587174 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
