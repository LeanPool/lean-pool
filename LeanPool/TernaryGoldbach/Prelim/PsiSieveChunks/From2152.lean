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

/-- Prime counts and logarithm checkpoints from `727714468` through `728124232`. -/
def gs2152 : List (ℕ × ℕ × ℕ) := [(23118, 20405451080, 20405451085), (23292, 0, 0), (23492, 0, 0),
  (23118, 0, 0), (22932, 0, 0), (22582, 0, 0), (22506, 0, 0), (22292, 0, 0), (22218, 0, 0), (22572,
  0, 0), (22018, 0, 0), (22754, 0, 0), (22938, 0, 0), (22726, 0, 0), (22586, 0, 0), (22590, 0, 0),
  (22806, 0, 0), (23224, 0, 0)]

theorem chunk2152 : resEqT (outerT3 2 1 1 10 727714468 727692073076217865 727694399300773505
  20405419296 20405419335 gs2152)
    728124232 728101370302559826 728103697154947096 20405982220 20405982259 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
