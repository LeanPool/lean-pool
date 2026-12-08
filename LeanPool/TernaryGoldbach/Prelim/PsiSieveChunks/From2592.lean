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

/-- Prime counts and logarithm checkpoints from `908519923` through `908933932`. -/
def gs2592 : List (ℕ × ℕ × ℕ) := [(16647, 20627345696, 20627345701), (16379, 0, 0), (16585, 0, 0),
  (16378, 0, 0), (16132, 0, 0), (16172, 0, 0), (15925, 0, 0), (15698, 0, 0), (16502, 0, 0), (15925,
  0, 0), (15905, 0, 0), (15945, 0, 0), (16028, 0, 0), (15905, 0, 0), (15780, 0, 0), (16255, 0, 0),
  (16359, 0, 0), (16605, 0, 0), (16482, 0, 0), (16544, 0, 0), (16173, 0, 0), (14873, 0, 0), (14543,
  0, 0), (14770, 0, 0), (14502, 0, 0), (14997, 0, 0)]

theorem chunk2592 : resEqT (outerT3 2 1 1 10 908519923 908476287386424960 908478856622999052
  20627327359 20627327395 gs2592)
    908933932 908888054459517014 908890624046827919 20627782949 20627782988 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
