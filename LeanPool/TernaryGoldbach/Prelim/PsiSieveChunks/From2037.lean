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

/-- Prime counts and logarithm checkpoints from `680351678` through `680752746`. -/
def gs2037 : List (ℕ × ℕ × ℕ) := [(24814, 20338156865, 20338156870), (24447, 0, 0), (24692, 0, 0),
  (24508, 0, 0), (24753, 0, 0), (25322, 0, 0), (25037, 0, 0), (24651, 0, 0), (24367, 0, 0), (23451,
  0, 0), (22963, 0, 0), (23044, 0, 0), (22536, 0, 0), (21824, 0, 0), (21296, 0, 0), (21864, 0, 0),
  (21499, 0, 0)]

theorem chunk2037 : resEqT (outerT3 2 1 1 10 680351678 680324325292956326 680326573918767438
  20338120375 20338120418 gs2037)
    680752746 680722022308830251 680724271615092235 20338709705 20338709743 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
