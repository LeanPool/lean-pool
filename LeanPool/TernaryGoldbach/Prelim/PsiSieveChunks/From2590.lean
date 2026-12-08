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

/-- Prime counts and logarithm checkpoints from `907706600` through `908115557`. -/
def gs2590 : List (ℕ × ℕ × ℕ) := [(18358, 20626451978, 20626451983), (18585, 0, 0), (17946, 0, 0),
  (18317, 0, 0), (17842, 0, 0), (17802, 0, 0), (17863, 0, 0), (17822, 0, 0), (17182, 0, 0), (17760,
  0, 0), (17905, 0, 0), (18193, 0, 0), (18565, 0, 0), (18069, 0, 0), (18008, 0, 0), (17348, 0, 0),
  (17182, 0, 0), (17080, 0, 0), (17079, 0, 0), (17080, 0, 0), (17554, 0, 0), (17368, 0, 0), (18049,
  0, 0)]

theorem chunk2590 : resEqT (outerT3 2 1 1 10 907706600 907664702526751716 907667271025944269
  20626431739 20626431775 gs2590)
    908115557 908073233908960398 908075802796640401 20626882174 20626882213 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
