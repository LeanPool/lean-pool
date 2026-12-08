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

/-- Prime counts and logarithm checkpoints from `951429170` through `951843008`. -/
def gs2696 : List (ℕ × ℕ × ℕ) := [(17945, 20673494660, 20673494665), (18420, 0, 0), (18669, 0, 0),
  (19165, 0, 0), (19165, 0, 0), (19144, 0, 0), (19124, 0, 0), (18752, 0, 0), (19061, 0, 0), (19413,
  0, 0), (19331, 0, 0), (19475, 0, 0), (19207, 0, 0), (18834, 0, 0), (18896, 0, 0), (19062, 0, 0),
  (18752, 0, 0), (18524, 0, 0), (17987, 0, 0), (17925, 0, 0), (18318, 0, 0), (18669, 0, 0)]

theorem chunk2696 : resEqT (outerT3 2 1 1 10 951429170 951385424695750840 951388048026861373
  20673475783 20673475819 gs2696)
    951843008 951799559905375146 951802183633026235 20673910653 20673910688 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
