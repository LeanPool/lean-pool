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

/-- Prime counts and logarithm checkpoints from `938754355` through `939171912`. -/
def gs2665 : List (ℕ × ℕ × ℕ) := [(24173, 20660090147, 20660090152), (23925, 0, 0), (23533, 0, 0),
  (22974, 0, 0), (23244, 0, 0), (22954, 0, 0), (23326, 0, 0), (23306, 0, 0), (23243, 0, 0), (24029,
  0, 0), (24235, 0, 0), (23698, 0, 0), (22893, 0, 0), (22417, 0, 0), (22892, 0, 0), (22170, 0, 0),
  (22624, 0, 0), (21921, 0, 0)]

theorem chunk2665 : resEqT (outerT3 2 1 1 10 938754355 938717250183817893 938719860196587496
  20660064383 20660064415 gs2665)
    939171912 939133596041986761 939136206553233823 20660509084 20660509116 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
