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

/-- Prime counts and logarithm checkpoints from `755338859` through `755744522`. -/
def gs2219 : List (ℕ × ℕ × ℕ) := [(17683, 20442700434, 20442700439), (17745, 0, 0), (17888, 0, 0),
  (17214, 0, 0), (17581, 0, 0), (17725, 0, 0), (17683, 0, 0), (17786, 0, 0), (18031, 0, 0), (17500,
  0, 0), (17561, 0, 0), (18297, 0, 0), (18604, 0, 0), (18236, 0, 0), (19094, 0, 0), (19504, 0, 0),
  (19319, 0, 0), (19503, 0, 0), (19954, 0, 0), (19462, 0, 0), (19360, 0, 0), (19933, 0, 0)]

theorem chunk2219 : resEqT (outerT3 2 1 1 10 755338859 755301576084089865 755303942720877492
  20442677006 20442677046 gs2219)
    755744522 755709637484352031 755712004609797501 20443213923 20443213963 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
