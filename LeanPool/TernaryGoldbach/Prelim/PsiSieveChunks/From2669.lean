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

/-- Prime counts and logarithm checkpoints from `940388706` through `940789686`. -/
def gs2669 : List (ℕ × ℕ × ℕ) := [(18493, 20661823527, 20661823532), (18452, 0, 0), (18844, 0, 0),
  (19216, 0, 0), (19051, 0, 0), (18844, 0, 0), (18576, 0, 0), (18927, 0, 0), (18658, 0, 0), (18493,
  0, 0), (18452, 0, 0), (18328, 0, 0), (18906, 0, 0), (18948, 0, 0), (19175, 0, 0), (19423, 0, 0),
  (19134, 0, 0), (19237, 0, 0), (20125, 0, 0), (20642, 0, 0), (21056, 0, 0)]

theorem chunk2669 : resEqT (outerT3 2 1 1 10 940388706 940345868160352064 940348479926761754
  20661803847 20661803880 gs2669)
    940789686 940749149220039025 940751761383560762 20662230156 20662230188 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
