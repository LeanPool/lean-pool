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

/-- Prime counts and logarithm checkpoints from `965489664` through `965917057`. -/
def gs2730 : List (ℕ × ℕ × ℕ) := [(31344, 20688178416, 20688178421), (30557, 0, 0), (31243, 0, 0),
  (30850, 0, 0), (31148, 0, 0), (31096, 0, 0), (31513, 0, 0), (30351, 0, 0), (30599, 0, 0), (30185,
  0, 0), (30020, 0, 0), (29854, 0, 0), (29193, 0, 0), (29440, 0, 0)]

theorem chunk2730 : resEqT (outerT3 2 1 1 10 965489664 965458863625206081 965461504765266843
  20688145941 20688145971 gs2730)
    965917057 965884154059548831 965886795850096255 20688588512 20688588542 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
