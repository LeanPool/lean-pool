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

/-- Prime counts and logarithm checkpoints from `767003248` through `767395160`. -/
def gs2248 : List (ℕ × ℕ × ℕ) := [(8592, 20458012793, 20458012798), (8900, 0, 0), (8797, 0, 0),
  (8941, 0, 0), (9022, 0, 0), (8961, 0, 0), (9125, 0, 0), (9247, 0, 0), (9104, 0, 0), (9125, 0, 0),
  (8470, 0, 0), (9145, 0, 0), (9227, 0, 0), (9800, 0, 0), (9718, 0, 0), (9861, 0, 0), (9615, 0, 0),
  (9800, 0, 0), (9841, 0, 0), (10127, 0, 0), (10087, 0, 0), (9820, 0, 0), (10250, 0, 0), (10413, 0,
  0), (10107, 0, 0), (10414, 0, 0), (10843, 0, 0), (10618, 0, 0), (11069, 0, 0), (10945, 0, 0),
  (10762, 0, 0), (10577, 0, 0), (9902, 0, 0), (10148, 0, 0), (9759, 0, 0), (9514, 0, 0), (9841, 0,
  0), (10331, 0, 0), (10557, 0, 0), (10537, 0, 0)]

theorem chunk2248 : resEqT (outerT3 2 1 1 10 767003248 766956451311901732 766958830327306825
  20458001573 20458001621 gs2248)
    767395160 767350149877250113 767352529140050615 20458512402 20458512457 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
