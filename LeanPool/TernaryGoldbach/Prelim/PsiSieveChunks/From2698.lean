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

/-- Prime counts and logarithm checkpoints from `952250859` through `952656609`. -/
def gs2698 : List (ℕ × ℕ × ℕ) := [(20137, 20674360209, 20674360214), (20344, 0, 0), (20262, 0, 0),
  (20427, 0, 0), (20282, 0, 0), (20055, 0, 0), (19910, 0, 0), (19559, 0, 0), (19910, 0, 0), (19641,
  0, 0), (19849, 0, 0), (19083, 0, 0), (18814, 0, 0), (18794, 0, 0), (18753, 0, 0), (19207, 0, 0),
  (17925, 0, 0), (18174, 0, 0), (17926, 0, 0), (18339, 0, 0), (18359, 0, 0)]

theorem chunk2698 : resEqT (outerT3 2 1 1 10 952250859 952209279503456830 952211903636363512
  20674339048 20674339083 gs2698)
    952656609 952613053303853779 952615677833966921 20674765054 20674765085 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
