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

/-- Prime counts and logarithm checkpoints from `746761774` through `747174874`. -/
def gs2198 : List (ℕ × ℕ × ℕ) := [(20943, 20431284824, 20431284829), (21719, 0, 0), (21924, 0, 0),
  (21740, 0, 0), (21453, 0, 0), (20984, 0, 0), (20923, 0, 0), (20166, 0, 0), (20106, 0, 0), (20657,
  0, 0), (20268, 0, 0), (19901, 0, 0), (20167, 0, 0), (20330, 0, 0), (20678, 0, 0), (20167, 0, 0),
  (20616, 0, 0), (20371, 0, 0), (20044, 0, 0), (19943, 0, 0)]

theorem chunk2198 : resEqT (outerT3 2 1 1 10 746761774 746728063845983715 746730420560237192
  20431256763 20431256802 gs2198)
    747174874 747140290179245903 747142647452261472 20431809798 20431809836 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
