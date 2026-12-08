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

/-- Prime counts and logarithm checkpoints from `829149328` through `829558860`. -/
def gs2399 : List (ℕ × ℕ × ℕ) := [(27380, 20535943846, 20535943851), (27714, 0, 0), (27660, 0, 0),
  (27030, 0, 0), (27190, 0, 0), (27438, 0, 0), (27848, 0, 0), (27684, 0, 0), (27280, 0, 0), (26994,
  0, 0), (26636, 0, 0), (26548, 0, 0), (27332, 0, 0), (27000, 0, 0), (27798, 0, 0)]

theorem chunk2399 : resEqT (outerT3 2 1 1 10 829149328 829121878884357262 829124342965572249
  20535910809 20535910843 gs2399)
    829558860 829531472209732523 829533936947969270 20536404607 20536404640 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
