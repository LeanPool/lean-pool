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

/-- Prime counts and logarithm checkpoints from `685250587` through `685665591`. -/
def gs2049 : List (ℕ × ℕ × ℕ) := [(21913, 20345327125, 20345327130), (21709, 0, 0), (21689, 0, 0),
  (21709, 0, 0), (21221, 0, 0), (21038, 0, 0), (21567, 0, 0), (21852, 0, 0), (21811, 0, 0), (21934,
  0, 0), (21689, 0, 0), (22320, 0, 0), (22605, 0, 0), (21913, 0, 0), (21649, 0, 0), (21384, 0, 0),
  (22442, 0, 0), (21995, 0, 0), (22564, 0, 0)]

theorem chunk2049 : resEqT (outerT3 2 1 1 10 685250587 685220145642962915 685222401442001975
  20345295130 20345295170 gs2049)
    685665591 685635419322177019 685637675772192352 20345900572 20345900613 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
