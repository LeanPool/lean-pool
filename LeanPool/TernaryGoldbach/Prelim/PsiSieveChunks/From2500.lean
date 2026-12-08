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

/-- Prime counts and logarithm checkpoints from `870884242` through `871287781`. -/
def gs2500 : List (ℕ × ℕ × ℕ) := [(28136, 20585051928, 20585051933), (27780, 0, 0), (27712, 0, 0),
  (28616, 0, 0), (29034, 0, 0), (28602, 0, 0), (28800, 0, 0), (28468, 0, 0), (29442, 0, 0), (29990,
  0, 0), (29447, 0, 0), (29109, 0, 0), (28903, 0, 0), (29500, 0, 0)]

theorem chunk2500 : resEqT (outerT3 2 1 1 10 870884242 870856895578259892 870859423326816367
  20585019606 20585019639 gs2500)
    871287781 871258410587080127 871260938981647589 20585482868 20585482901 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
