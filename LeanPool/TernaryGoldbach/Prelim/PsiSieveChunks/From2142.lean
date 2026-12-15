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

/-- Prime counts and logarithm checkpoints from `723593580` through `724011030`. -/
def gs2142 : List (ℕ × ℕ × ℕ) := [(23220, 20399772526, 20399772531), (23566, 0, 0), (23250, 0, 0),
  (23112, 0, 0), (23820, 0, 0), (23772, 0, 0), (23652, 0, 0), (23720, 0, 0), (23076, 0, 0), (23104,
  0, 0), (23624, 0, 0), (23020, 0, 0), (23066, 0, 0), (22248, 0, 0), (22732, 0, 0), (22724, 0, 0),
  (22792, 0, 0), (22952, 0, 0)]

theorem chunk2142 : resEqT (outerT3 2 1 1 10 723593580 723570489317104189 723572808922718975
  20399740419 20399740457 gs2142)
    724011030 723988444779721247 723990765042372597 20400317167 20400317206 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
