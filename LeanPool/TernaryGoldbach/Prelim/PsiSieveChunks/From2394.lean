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

/-- Prime counts and logarithm checkpoints from `827053306` through `827479252`. -/
def gs2394 : List (ℕ × ℕ × ℕ) := [(28436, 20533414087, 20533414092), (28656, 0, 0), (29050, 0, 0),
  (28866, 0, 0), (28050, 0, 0), (28868, 0, 0), (29059, 0, 0), (28419, 0, 0), (28091, 0, 0), (28509,
  0, 0), (27582, 0, 0), (27910, 0, 0), (27756, 0, 0), (28404, 0, 0), (28290, 0, 0)]

theorem chunk2394 : resEqT (outerT3 2 1 1 10 827053306 827025724397390569 827028184984091862
  20533379690 20533379725 gs2394)
    827479252 827451365820162247 827453827118845909 20533894576 20533894610 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
