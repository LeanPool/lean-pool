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

/-- Prime counts and logarithm checkpoints from `844035496` through `844450890`. -/
def gs2435 : List (ℕ × ℕ × ℕ) := [(22430, 20553731680, 20553731685), (22902, 0, 0), (22810, 0, 0),
  (22992, 0, 0), (22478, 0, 0), (22690, 0, 0), (22872, 0, 0), (23040, 0, 0), (23426, 0, 0), (22974,
  0, 0), (22602, 0, 0), (22590, 0, 0), (23320, 0, 0), (23726, 0, 0), (23634, 0, 0), (23748, 0, 0),
  (23400, 0, 0), (23760, 0, 0)]

theorem chunk2435 : resEqT (outerT3 2 1 1 10 844035496 844013667948152056 844016155145315985
  20553705089 20553705125 gs2435)
    844450890 844427542034000594 844430029782172214 20554197120 20554197158 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
