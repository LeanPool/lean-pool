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

/-- Prime counts and logarithm checkpoints from `728124232` through `728537070`. -/
def gs2153 : List (ℕ × ℕ × ℕ) := [(22950, 20406013756, 20406013761), (22704, 0, 0), (22632, 0, 0),
  (22314, 0, 0), (22494, 0, 0), (22442, 0, 0), (22992, 0, 0), (23022, 0, 0), (22060, 0, 0), (23168,
  0, 0), (22696, 0, 0), (23112, 0, 0), (23688, 0, 0), (23472, 0, 0), (23832, 0, 0), (23768, 0, 0),
  (23070, 0, 0), (22422, 0, 0)]

theorem chunk2153 : resEqT (outerT3 2 1 1 10 728124232 728101370302559826 728103697154947096
  20405982220 20405982259 gs2153)
    728537070 728515004992358177 728517332483633780 20406549048 20406549086 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
