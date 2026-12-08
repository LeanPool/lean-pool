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

/-- Prime counts and logarithm checkpoints from `939171912` through `939574767`. -/
def gs2666 : List (ℕ × ℕ × ℕ) := [(22975, 20660533561, 20660533566), (22314, 0, 0), (22583, 0, 0),
  (22913, 0, 0), (23265, 0, 0), (22810, 0, 0), (22294, 0, 0), (22397, 0, 0), (23471, 0, 0), (22417,
  0, 0), (22480, 0, 0), (22294, 0, 0), (22562, 0, 0), (22128, 0, 0), (21571, 0, 0), (21860, 0, 0),
  (21571, 0, 0), (20950, 0, 0)]

theorem chunk2666 : resEqT (outerT3 2 1 1 10 939171912 939133596041986761 939136206553233823
  20660509084 20660509116 gs2666)
    939574767 939533608063771308 939536219037002191 20660937938 20660937972 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
