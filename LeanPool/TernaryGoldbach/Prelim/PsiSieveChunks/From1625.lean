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

/-- Prime counts and logarithm checkpoints from `512491282` through `512899061`. -/
def gs1625 : List (ℕ × ℕ × ℕ) := [(12133, 20054817930, 20054817935), (11893, 0, 0), (11893, 0, 0),
  (12355, 0, 0), (12274, 0, 0), (12033, 0, 0), (12234, 0, 0), (11974, 0, 0), (11833, 0, 0), (12174,
  0, 0), (12394, 0, 0), (12254, 0, 0), (12716, 0, 0), (12675, 0, 0), (12936, 0, 0), (12836, 0, 0),
  (12936, 0, 0), (12154, 0, 0), (12355, 0, 0), (11933, 0, 0), (12335, 0, 0), (12194, 0, 0), (12415,
  0, 0), (12314, 0, 0), (12676, 0, 0), (13136, 0, 0), (13117, 0, 0), (13177, 0, 0), (12475, 0, 0),
  (12375, 0, 0), (11994, 0, 0), (11953, 0, 0), (11633, 0, 0)]

theorem chunk1625 : resEqT (outerT3 2 1 1 10 512491282 512458139285131849 512460118262852894
  20054794232 20054794284 gs1625)
    512899061 512865480026981730 512867459495250401 20055589593 20055589650 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
