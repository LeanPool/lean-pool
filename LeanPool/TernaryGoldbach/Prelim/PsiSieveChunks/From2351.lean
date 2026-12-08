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

/-- Prime counts and logarithm checkpoints from `809204250` through `809620962`. -/
def gs2351 : List (ℕ × ℕ × ℕ) := [(26260, 20511594364, 20511594369), (25676, 0, 0), (25824, 0, 0),
  (25860, 0, 0), (25518, 0, 0), (25684, 0, 0), (25218, 0, 0), (24336, 0, 0), (23912, 0, 0), (23292,
  0, 0), (24042, 0, 0), (23650, 0, 0), (23786, 0, 0), (23280, 0, 0), (23458, 0, 0), (23096, 0, 0),
  (23820, 0, 0)]

theorem chunk2351 : resEqT (outerT3 2 1 1 10 809204250 809178093348397285 809180526021568035
  20511561899 20511561934 gs2351)
    809620962 809597539217995321 809599972512020462 20512076729 20512076765 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
