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

/-- Prime counts and logarithm checkpoints from `204863386` through `205269960`. -/
def gs866 : List (ℕ × ℕ × ℕ) := [(11943, 19137912198, 19137912203), (12363, 0, 0), (11905, 0, 0),
  (12230, 0, 0), (12651, 0, 0), (12651, 0, 0), (12460, 0, 0), (12498, 0, 0), (12518, 0, 0), (12211,
  0, 0), (12134, 0, 0), (12499, 0, 0), (12402, 0, 0), (12001, 0, 0), (11656, 0, 0), (11101, 0, 0),
  (11044, 0, 0), (11216, 0, 0), (11542, 0, 0), (11465, 0, 0), (11924, 0, 0), (11465, 0, 0), (11255,
  0, 0), (10393, 0, 0), (10566, 0, 0), (10432, 0, 0), (10948, 0, 0), (11216, 0, 0), (10987, 0, 0),
  (10585, 0, 0), (11083, 0, 0), (11331, 0, 0), (11044, 0, 0), (11408, 0, 0), (11447, 0, 0)]

theorem chunk866 : resEqT (outerT3 2 1 1 10 204863386 204846702908345071 204847968113450219
  19137853832 19137853981 gs866)
    205269960 205252713777281619 205253980189241681 19139836475 19139836624 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
