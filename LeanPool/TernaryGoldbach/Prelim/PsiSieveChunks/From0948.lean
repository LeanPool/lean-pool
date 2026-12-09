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

/-- Prime counts and logarithm checkpoints from `236514677` through `236923797`. -/
def gs948 : List (ℕ × ℕ × ℕ) := [(9255, 19281559951, 19281559956), (9217, 0, 0), (9584, 0, 0),
  (9198, 0, 0), (9429, 0, 0), (10047, 0, 0), (10335, 0, 0), (10413, 0, 0), (10683, 0, 0), (10162, 0,
  0), (10336, 0, 0), (10490, 0, 0), (10779, 0, 0), (10259, 0, 0), (10683, 0, 0), (11011, 0, 0),
  (10471, 0, 0), (10181, 0, 0), (9873, 0, 0), (9912, 0, 0), (9989, 0, 0), (10143, 0, 0), (9874, 0,
  0), (9526, 0, 0), (9680, 0, 0), (9854, 0, 0), (9893, 0, 0), (10490, 0, 0), (10452, 0, 0), (10086,
  0, 0), (10201, 0, 0), (10857, 0, 0), (10683, 0, 0), (10934, 0, 0), (10491, 0, 0), (10760, 0, 0),
  (10549, 0, 0), (10664, 0, 0), (11011, 0, 0), (10665, 0, 0)]

theorem chunk948 : resEqT (outerT3 2 1 1 10 236514677 236493174725301858 236494521772474122
  19281520765 19281520884 gs948)
    236923797 236903889050308688 236905237020731335 19283249056 19283249176 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
