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

/-- Prime counts and logarithm checkpoints from `729368328` through `729785312`. -/
def gs2156 : List (ℕ × ℕ × ℕ) := [(27239, 20407726756, 20407726761), (26858, 0, 0), (26306, 0, 0),
  (26899, 0, 0), (27286, 0, 0), (26408, 0, 0), (26124, 0, 0), (26388, 0, 0), (25919, 0, 0), (25633,
  0, 0), (25103, 0, 0), (25776, 0, 0), (25573, 0, 0), (25613, 0, 0), (25082, 0, 0), (24777, 0, 0)]

theorem chunk2156 : resEqT (outerT3 2 1 1 10 729368328 729341553878944707 729343882774937489
  20407689394 20407689433 gs2156)
    729785312 729756366023704457 729758695646678090 20408260936 20408260974 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
