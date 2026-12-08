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

/-- Prime counts and logarithm checkpoints from `854001852` through `854410158`. -/
def gs2459 : List (ℕ × ℕ × ℕ) := [(25098, 20565473306, 20565473311), (25338, 0, 0), (25720, 0, 0),
  (25688, 0, 0), (25602, 0, 0), (25672, 0, 0), (25098, 0, 0), (25032, 0, 0), (24830, 0, 0), (24802,
  0, 0), (24696, 0, 0), (25934, 0, 0), (26190, 0, 0), (25746, 0, 0), (25954, 0, 0), (26906, 0, 0)]

theorem chunk2459 : resEqT (outerT3 2 1 1 10 854001852 853976343372923249 853978845491847943
  20565443903 20565443937 gs2459)
    854410158 854383666971837940 854386169682975294 20565921897 20565921931 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
