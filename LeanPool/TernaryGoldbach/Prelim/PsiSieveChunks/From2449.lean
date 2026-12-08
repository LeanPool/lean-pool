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

/-- Prime counts and logarithm checkpoints from `849858150` through `850263202`. -/
def gs2449 : List (ℕ × ℕ × ℕ) := [(22852, 20560606898, 20560606903), (23288, 0, 0), (23652, 0, 0),
  (23728, 0, 0), (24086, 0, 0), (23706, 0, 0), (23628, 0, 0), (24012, 0, 0), (23890, 0, 0), (23676,
  0, 0), (23748, 0, 0), (24194, 0, 0), (23350, 0, 0), (23930, 0, 0), (24468, 0, 0), (24094, 0, 0),
  (24750, 0, 0)]

theorem chunk2449 : resEqT (outerT3 2 1 1 10 849858150 849834790628446111 849837286486492314
  20560579995 20560580028 gs2449)
    850263202 850238851542942644 850241347952266149 20561056491 20561056526 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
