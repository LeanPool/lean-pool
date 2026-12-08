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

/-- Prime counts and logarithm checkpoints from `675818934` through `676220419`. -/
def gs2026 : List (ℕ × ℕ × ℕ) := [(24826, 20331472481, 20331472486), (24663, 0, 0), (24683, 0, 0),
  (24480, 0, 0), (24887, 0, 0), (24582, 0, 0), (24907, 0, 0), (25700, 0, 0), (25395, 0, 0), (25883,
  0, 0), (25131, 0, 0), (25274, 0, 0), (25009, 0, 0), (24969, 0, 0), (25537, 0, 0), (25559, 0, 0)]

theorem chunk2026 : resEqT (outerT3 2 1 1 10 675818934 675791766991415778 675794007831333255
  20331435730 20331435769 gs2026)
    676220419 676193745310924366 676195986885286627 20332029624 20332029668 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
