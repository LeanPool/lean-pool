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

/-- Prime counts and logarithm checkpoints from `899625004` through `900028774`. -/
def gs2570 : List (ℕ × ℕ × ℕ) := [(13918, 20617504041, 20617504046), (13793, 0, 0), (13752, 0, 0),
  (13670, 0, 0), (13835, 0, 0), (13402, 0, 0), (14020, 0, 0), (13732, 0, 0), (13505, 0, 0), (12969,
  0, 0), (13031, 0, 0), (13381, 0, 0), (13010, 0, 0), (13052, 0, 0), (13402, 0, 0), (13051, 0, 0),
  (12103, 0, 0), (12103, 0, 0), (11980, 0, 0), (11999, 0, 0), (11031, 0, 0), (11031, 0, 0), (11010,
  0, 0), (10887, 0, 0), (11217, 0, 0), (11134, 0, 0), (11505, 0, 0), (12103, 0, 0), (12474, 0, 0),
  (12474, 0, 0), (12536, 0, 0), (12660, 0, 0)]

theorem chunk2570 : resEqT (outerT3 2 1 1 10 899625004 899578934568200654 899581497063792255
  20617488554 20617488594 gs2570)
    900028774 899981309728377328 899983872499619949 20617937269 20617937313 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
