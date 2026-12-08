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

/-- Prime counts and logarithm checkpoints from `727301520` through `727714468`. -/
def gs2151 : List (ℕ × ℕ × ℕ) := [(24828, 20404885829, 20404885834), (24042, 0, 0), (24076, 0, 0),
  (23252, 0, 0), (22930, 0, 0), (22982, 0, 0), (22662, 0, 0), (22888, 0, 0), (22658, 0, 0), (23128,
  0, 0), (23156, 0, 0), (22270, 0, 0), (22556, 0, 0), (22332, 0, 0), (22240, 0, 0), (22008, 0, 0),
  (22190, 0, 0), (22750, 0, 0)]

theorem chunk2151 : resEqT (outerT3 2 1 1 10 727301520 727277441059519155 727279766642260251
  20404851678 20404851715 gs2151)
    727714468 727692073076217865 727694399300773505 20405419296 20405419335 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
