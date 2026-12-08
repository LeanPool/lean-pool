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

/-- Prime counts and logarithm checkpoints from `696775282` through `697182318`. -/
def gs2077 : List (ℕ × ℕ × ℕ) := [(19958, 20362002150, 20362002155), (19720, 0, 0), (20208, 0, 0),
  (20462, 0, 0), (20862, 0, 0), (21040, 0, 0), (20424, 0, 0), (20084, 0, 0), (20370, 0, 0), (20038,
  0, 0), (20162, 0, 0), (20220, 0, 0), (19902, 0, 0), (20200, 0, 0), (20264, 0, 0), (20274, 0, 0),
  (20338, 0, 0), (20552, 0, 0), (20962, 0, 0), (20996, 0, 0)]

theorem chunk2077 : resEqT (outerT3 2 1 1 10 696775282 696755753339470619 696758028500127005
  20361973486 20361973529 gs2077)
    697182318 697161674808416696 697163950551755770 20362557489 20362557531 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
