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

/-- Prime counts and logarithm checkpoints from `898403914` through `898811182`. -/
def gs2567 : List (ℕ × ℕ × ℕ) := [(16452, 20616148628, 20616148633), (15978, 0, 0), (16638, 0, 0),
  (16390, 0, 0), (16267, 0, 0), (16390, 0, 0), (16411, 0, 0), (16494, 0, 0), (16122, 0, 0), (16040,
  0, 0), (16164, 0, 0), (15937, 0, 0), (15422, 0, 0), (15895, 0, 0), (15628, 0, 0), (15525, 0, 0),
  (15421, 0, 0), (15257, 0, 0), (15298, 0, 0), (15195, 0, 0), (15091, 0, 0), (15587, 0, 0), (14721,
  0, 0), (14720, 0, 0), (14226, 0, 0), (13999, 0, 0)]

theorem chunk2567 : resEqT (outerT3 2 1 1 10 898403914 898360419727282722 898362981251638309
  20616130299 20616130336 gs2567)
    898811182 898765530963472177 898768092831373115 20616583521 20616583556 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
