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

/-- Prime counts and logarithm checkpoints from `338855020` through `339259109`. -/
def gs1199 : List (ℕ × ℕ × ℕ) := [(12708, 19641120404, 19641120409), (12336, 0, 0), (12237, 0, 0),
  (12885, 0, 0), (13435, 0, 0), (12905, 0, 0), (12807, 0, 0), (12552, 0, 0), (12630, 0, 0), (12885,
  0, 0), (12964, 0, 0), (12945, 0, 0), (12787, 0, 0), (13082, 0, 0), (13534, 0, 0), (13062, 0, 0),
  (13416, 0, 0), (13514, 0, 0), (12964, 0, 0), (13161, 0, 0), (12670, 0, 0), (13494, 0, 0), (13299,
  0, 0), (13357, 0, 0), (13495, 0, 0), (12925, 0, 0), (13652, 0, 0), (13554, 0, 0), (13062, 0, 0),
  (12847, 0, 0), (12925, 0, 0)]

theorem chunk1199 : resEqT (outerT3 2 1 1 10 338855020 338830912832683401 338832532286174730
  19641082864 19641082943 gs1199)
    339259109 339234941750636890 339236561996098020 19642274665 19642274745 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
