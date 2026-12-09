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

/-- Prime counts and logarithm checkpoints from `214915206` through `215318613`. -/
def gs891 : List (ℕ × ℕ × ℕ) := [(11493, 19185807591, 19185807596), (11167, 0, 0), (11532, 0, 0),
  (11723, 0, 0), (12088, 0, 0), (11992, 0, 0), (11685, 0, 0), (11896, 0, 0), (12280, 0, 0), (12415,
  0, 0), (12376, 0, 0), (12606, 0, 0), (12836, 0, 0), (13413, 0, 0), (12932, 0, 0), (12396, 0, 0),
  (12433, 0, 0), (12607, 0, 0), (12741, 0, 0), (13278, 0, 0), (12875, 0, 0), (13240, 0, 0), (13336,
  0, 0), (12741, 0, 0), (12875, 0, 0), (12818, 0, 0), (12876, 0, 0), (13278, 0, 0), (13317, 0, 0),
  (13259, 0, 0), (13183, 0, 0), (13720, 0, 0)]

theorem chunk891 : resEqT (outerT3 2 1 1 10 214915206 214897379947552163 214898674144837556
  19185754055 19185754184 gs891)
    215318613 215303504053677551 215304799495844661 19187629338 19187629482 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
