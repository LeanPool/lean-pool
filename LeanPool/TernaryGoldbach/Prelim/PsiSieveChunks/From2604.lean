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

/-- Prime counts and logarithm checkpoints from `913499764` through `913903977`. -/
def gs2604 : List (ℕ × ℕ × ℕ) := [(24471, 20632820461, 20632820466), (25730, 0, 0), (25998, 0, 0),
  (25709, 0, 0), (25483, 0, 0), (26246, 0, 0), (25730, 0, 0), (26184, 0, 0), (25813, 0, 0), (26493,
  0, 0), (25648, 0, 0), (25607, 0, 0), (24389, 0, 0), (23832, 0, 0), (23254, 0, 0), (23626, 0, 0)]

theorem chunk2604 : resEqT (outerT3 2 1 1 10 913499764 913463787138077127 913466362426937712
  20632793659 20632793690 gs2604)
    913903977 913867843178213158 913870419009528227 20633236050 20633236082 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
