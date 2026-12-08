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

/-- Prime counts and logarithm checkpoints from `682808138` through `683217557`. -/
def gs2043 : List (ℕ × ℕ × ℕ) := [(18898, 20341752141, 20341752146), (18817, 0, 0), (18654, 0, 0),
  (18248, 0, 0), (18125, 0, 0), (18003, 0, 0), (17474, 0, 0), (17149, 0, 0), (17251, 0, 0), (17800,
  0, 0), (17189, 0, 0), (17007, 0, 0), (17515, 0, 0), (18207, 0, 0), (18675, 0, 0), (17861, 0, 0),
  (18044, 0, 0), (18003, 0, 0), (17597, 0, 0), (17434, 0, 0), (17230, 0, 0), (17109, 0, 0), (17129,
  0, 0)]

theorem chunk2043 : resEqT (outerT3 2 1 1 10 682808138 682774775748239825 682777028170176212
  20341724447 20341724487 gs2043)
    683217557 683182592397443974 683184845342750543 20342323878 20342323920 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
