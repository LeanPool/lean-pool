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

/-- Prime counts and logarithm checkpoints from `829558860` through `829959467`. -/
def gs2400 : List (ℕ × ℕ × ℕ) := [(28318, 20536438757, 20536438762), (27744, 0, 0), (28140, 0, 0),
  (28980, 0, 0), (28610, 0, 0), (28960, 0, 0), (28956, 0, 0), (28904, 0, 0), (29115, 0, 0), (28609,
  0, 0), (27890, 0, 0), (28773, 0, 0), (28978, 0, 0), (28630, 0, 0)]

theorem chunk2400 : resEqT (outerT3 2 1 1 10 829558860 829531472209732523 829533936947969270
  20536404607 20536404640 gs2400)
    829959467 829930211398373237 829932676806611697 20536887408 20536887441 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
