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

/-- Prime counts and logarithm checkpoints from `338444827` through `338855020`. -/
def gs1198 : List (ℕ × ℕ × ℕ) := [(11627, 19639905996, 19639906001), (11805, 0, 0), (11607, 0, 0),
  (11981, 0, 0), (11451, 0, 0), (11530, 0, 0), (11706, 0, 0), (11706, 0, 0), (11726, 0, 0), (11804,
  0, 0), (11529, 0, 0), (11608, 0, 0), (12217, 0, 0), (12119, 0, 0), (11706, 0, 0), (11589, 0, 0),
  (11490, 0, 0), (11412, 0, 0), (11254, 0, 0), (11137, 0, 0), (11176, 0, 0), (10705, 0, 0), (10646,
  0, 0), (10901, 0, 0), (11117, 0, 0), (11019, 0, 0), (10901, 0, 0), (10842, 0, 0), (11078, 0, 0),
  (10980, 0, 0), (10941, 0, 0), (10842, 0, 0), (11000, 0, 0), (11274, 0, 0), (11569, 0, 0), (12198,
  0, 0)]

theorem chunk1198 : resEqT (outerT3 2 1 1 10 338444827 338419661183896161 338421279931096192
  19639871605 19639871681 gs1198)
    338855020 338830912832683401 338832532286174730 19641082864 19641082943 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
