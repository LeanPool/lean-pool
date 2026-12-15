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

/-- Prime counts and logarithm checkpoints from `931319750` through `931722193`. -/
def gs2647 : List (ℕ × ℕ × ℕ) := [(22366, 20652137237, 20652137242), (22140, 0, 0), (22636, 0, 0),
  (22511, 0, 0), (22140, 0, 0), (22388, 0, 0), (21644, 0, 0), (22429, 0, 0), (22760, 0, 0), (22264,
  0, 0), (22408, 0, 0), (21892, 0, 0), (22492, 0, 0), (22326, 0, 0), (23007, 0, 0), (22161, 0, 0),
  (22718, 0, 0), (22161, 0, 0)]

theorem chunk2647 : resEqT (outerT3 2 1 1 10 931319750 931281081860557961 931283682699274796
  20652113208 20652113239 gs2647)
    931722193 931683120516622768 931685721822912296 20652545237 20652545267 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
