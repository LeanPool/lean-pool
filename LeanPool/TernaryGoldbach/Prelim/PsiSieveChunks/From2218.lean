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

/-- Prime counts and logarithm checkpoints from `754929894` through `755338859`. -/
def gs2218 : List (ℕ × ℕ × ℕ) := [(14883, 20442155159, 20442155164), (14698, 0, 0), (14453, 0, 0),
  (14842, 0, 0), (14821, 0, 0), (14903, 0, 0), (15046, 0, 0), (15250, 0, 0), (14454, 0, 0), (14065,
  0, 0), (14105, 0, 0), (14085, 0, 0), (14392, 0, 0), (14351, 0, 0), (14638, 0, 0), (14433, 0, 0),
  (14310, 0, 0), (14658, 0, 0), (15312, 0, 0), (15046, 0, 0), (15598, 0, 0), (15639, 0, 0), (15987,
  0, 0), (16252, 0, 0), (16948, 0, 0), (17724, 0, 0), (18072, 0, 0)]

theorem chunk2218 : resEqT (outerT3 2 1 1 10 754929894 754889825313575320 754892191543972913
  20442135429 20442135465 gs2218)
    755338859 755301576084089865 755303942720877492 20442677006 20442677046 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
