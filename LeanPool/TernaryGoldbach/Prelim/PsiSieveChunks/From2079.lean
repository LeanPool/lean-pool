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

/-- Prime counts and logarithm checkpoints from `697601382` through `698023252`. -/
def gs2079 : List (ℕ × ℕ × ℕ) := [(22758, 20363191032, 20363191037), (22660, 0, 0), (23342, 0, 0),
  (23694, 0, 0), (23674, 0, 0), (24458, 0, 0), (23772, 0, 0), (23268, 0, 0), (23994, 0, 0), (24180,
  0, 0), (23914, 0, 0), (23942, 0, 0), (23598, 0, 0), (22812, 0, 0), (23218, 0, 0), (22940, 0, 0),
  (22720, 0, 0), (22926, 0, 0)]

theorem chunk2079 : resEqT (outerT3 2 1 1 10 697601382 697579113079504353 697581389473015026
  20363158389 20363158430 gs2079)
    698023252 698000677114984693 698002954204529251 20363762953 20363762993 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
