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

/-- Prime counts and logarithm checkpoints from `973050000` through `973450586`. -/
def gs2748 : List (ℕ × ℕ × ℕ) := [(28479, 20695975291, 20695975296), (28354, 0, 0), (28127, 0, 0),
  (27154, 0, 0), (26533, 0, 0), (26388, 0, 0), (25830, 0, 0), (26037, 0, 0), (26616, 0, 0), (26202,
  0, 0), (26223, 0, 0), (25416, 0, 0), (25933, 0, 0), (26492, 0, 0), (26802, 0, 0)]

theorem chunk2748 : resEqT (outerT3 2 1 1 10 973050000 973016091816929739 973018744023138151
  20695946010 20695946040 gs2748)
    973450586 973414140652276077 973416793386983244 20696357608 20696357635 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
