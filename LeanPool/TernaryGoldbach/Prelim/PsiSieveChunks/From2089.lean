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

/-- Prime counts and logarithm checkpoints from `701776972` through `702191350`. -/
def gs2089 : List (ℕ × ℕ × ℕ) := [(23274, 20369159369, 20369159374), (22932, 0, 0), (22830, 0, 0),
  (21932, 0, 0), (22582, 0, 0), (22974, 0, 0), (23720, 0, 0), (23632, 0, 0), (24024, 0, 0), (23816,
  0, 0), (22504, 0, 0), (22710, 0, 0), (22664, 0, 0), (22876, 0, 0), (23024, 0, 0), (23044, 0, 0),
  (22658, 0, 0), (23182, 0, 0)]

theorem chunk2089 : resEqT (outerT3 2 1 1 10 701776972 701754312288373986 701756595850546759
  20369126188 20369126230 gs2089)
    702191350 702168524136367071 702170808366030969 20369716483 20369716523 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
