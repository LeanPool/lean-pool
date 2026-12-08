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

/-- Prime counts and logarithm checkpoints from `679514903` through `679933803`. -/
def gs2035 : List (ℕ × ℕ × ℕ) := [(24405, 20336925636, 20336925641), (24364, 0, 0), (23938, 0, 0),
  (24344, 0, 0), (23816, 0, 0), (23347, 0, 0), (23633, 0, 0), (23958, 0, 0), (24548, 0, 0), (24995,
  0, 0), (25118, 0, 0), (25259, 0, 0), (25850, 0, 0), (25728, 0, 0), (25362, 0, 0), (25036, 0, 0),
  (25199, 0, 0)]

theorem chunk2035 : resEqT (outerT3 2 1 1 10 679514903 679487173315211026 679489420448821971
  20336889701 20336889745 gs2035)
    679933803 679907176759445268 679909424642754123 20337505984 20337506022 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
