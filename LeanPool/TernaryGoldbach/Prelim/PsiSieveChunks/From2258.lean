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

/-- Prime counts and logarithm checkpoints from `771042869` through `771446874`. -/
def gs2258 : List (ℕ × ℕ × ℕ) := [(15532, 20463274673, 20463274678), (15983, 0, 0), (16248, 0, 0),
  (16330, 0, 0), (16106, 0, 0), (16514, 0, 0), (16146, 0, 0), (16412, 0, 0), (15676, 0, 0), (16310,
  0, 0), (16187, 0, 0), (15798, 0, 0), (15778, 0, 0), (15389, 0, 0), (15287, 0, 0), (15594, 0, 0),
  (15451, 0, 0), (15921, 0, 0), (16515, 0, 0), (16310, 0, 0), (16944, 0, 0), (16924, 0, 0), (17088,
  0, 0), (16515, 0, 0), (17047, 0, 0)]

theorem chunk2258 : resEqT (outerT3 2 1 1 10 771042869 771002866447297959 771005248775765954
  20463254511 20463254550 gs2258)
    771446874 771408228037576236 771410610781845080 20463778346 20463778386 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
