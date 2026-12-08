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

/-- Prime counts and logarithm checkpoints from `813761308` through `814179238`. -/
def gs2362 : List (ℕ × ℕ × ℕ) := [(27390, 20517211303, 20517211308), (28254, 0, 0), (28830, 0, 0),
  (28638, 0, 0), (28213, 0, 0), (28109, 0, 0), (27782, 0, 0), (27145, 0, 0), (27741, 0, 0), (28007,
  0, 0), (27905, 0, 0), (27412, 0, 0), (27618, 0, 0), (28171, 0, 0), (26715, 0, 0)]

theorem chunk2362 : resEqT (outerT3 2 1 1 10 813761308 813733880241205168 813736319955858041
  20517177631 20517177665 gs2362)
    814179238 814149193807674852 814151634215734236 20517691075 20517691113 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
