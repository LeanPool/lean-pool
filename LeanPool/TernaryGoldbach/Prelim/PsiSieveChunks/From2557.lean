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

/-- Prime counts and logarithm checkpoints from `894317148` through `894732943`. -/
def gs2557 : List (ℕ × ℕ × ℕ) := [(20633, 20611594090, 20611594095), (19850, 0, 0), (19602, 0, 0),
  (19623, 0, 0), (19541, 0, 0), (19787, 0, 0), (19768, 0, 0), (19128, 0, 0), (19293, 0, 0), (19603,
  0, 0), (20220, 0, 0), (20098, 0, 0), (20056, 0, 0), (20303, 0, 0), (20468, 0, 0), (20283, 0, 0),
  (19314, 0, 0), (19479, 0, 0), (19829, 0, 0), (19479, 0, 0), (19438, 0, 0)]

theorem chunk2557 : resEqT (outerT3 2 1 1 10 894317148 894277971463666992 894280529249355387
  20611571005 20611571038 gs2557)
    894732943 894692969301486979 894695527533361561 20612035825 20612035863 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
