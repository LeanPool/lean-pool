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

/-- Prime counts and logarithm checkpoints from `893915771` through `894317148`. -/
def gs2556 : List (ℕ × ℕ × ℕ) := [(20096, 20611144591, 20611144596), (20303, 0, 0), (20200, 0, 0),
  (19746, 0, 0), (19767, 0, 0), (19601, 0, 0), (19417, 0, 0), (19767, 0, 0), (19828, 0, 0), (19561,
  0, 0), (20612, 0, 0), (20056, 0, 0), (19684, 0, 0), (20118, 0, 0), (19993, 0, 0), (20654, 0, 0),
  (20426, 0, 0), (21148, 0, 0), (20489, 0, 0), (19911, 0, 0)]

theorem chunk2556 : resEqT (outerT3 2 1 1 10 893915771 893876071029684858 893878628377262197
  20611122095 20611122130 gs2556)
    894317148 894277971463666992 894280529249355387 20611571005 20611571038 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
