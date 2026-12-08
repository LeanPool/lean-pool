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

/-- Prime counts and logarithm checkpoints from `775521427` through `775927982`. -/
def gs2269 : List (ℕ × ℕ × ℕ) := [(17624, 20469068893, 20469068898), (17911, 0, 0), (17563, 0, 0),
  (17133, 0, 0), (16868, 0, 0), (16621, 0, 0), (17256, 0, 0), (17441, 0, 0), (16949, 0, 0), (16990,
  0, 0), (16601, 0, 0), (15660, 0, 0), (15311, 0, 0), (15168, 0, 0), (14473, 0, 0), (14697, 0, 0),
  (14534, 0, 0), (14759, 0, 0), (14513, 0, 0), (14596, 0, 0), (14472, 0, 0), (14534, 0, 0), (13797,
  0, 0), (13920, 0, 0), (13837, 0, 0), (13327, 0, 0)]

theorem chunk2269 : resEqT (outerT3 2 1 1 10 775521427 775483355116745375 775485742229245074
  20469046151 20469046189 gs2269)
    775927982 775885720105162975 775888107617479264 20469570250 20469570285 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
