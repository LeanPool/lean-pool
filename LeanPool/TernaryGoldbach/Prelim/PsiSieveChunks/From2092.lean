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

/-- Prime counts and logarithm checkpoints from `703013082` through `703428652`. -/
def gs2092 : List (ℕ × ℕ × ℕ) := [(23148, 20370918982, 20370918987), (22896, 0, 0), (23194, 0, 0),
  (22962, 0, 0), (23250, 0, 0), (22710, 0, 0), (22506, 0, 0), (22410, 0, 0), (22184, 0, 0), (22380,
  0, 0), (22918, 0, 0), (22938, 0, 0), (23648, 0, 0), (23262, 0, 0), (23728, 0, 0), (23996, 0, 0),
  (23820, 0, 0), (23620, 0, 0)]

theorem chunk2092 : resEqT (outerT3 2 1 1 10 703013082 702990587335280228 702992872842141099
  20370886039 20370886078 gs2092)
    703428652 703405384994988100 703407671171072341 20371476991 20371477032 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
