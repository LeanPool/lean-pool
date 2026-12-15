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

/-- Prime counts and logarithm checkpoints from `795189608` through `795590532`. -/
def gs2317 : List (ℕ × ℕ × ℕ) := [(23221, 20494120344, 20494120349), (23036, 0, 0), (22995, 0, 0),
  (22913, 0, 0), (22299, 0, 0), (23425, 0, 0), (23016, 0, 0), (23201, 0, 0), (23528, 0, 0), (23836,
  0, 0), (23938, 0, 0), (23774, 0, 0), (24430, 0, 0), (24062, 0, 0), (24143, 0, 0), (24184, 0, 0),
  (24923, 0, 0)]

theorem chunk2317 : resEqT (outerT3 2 1 1 10 795189608 795156430810423493 795158841454162799
  20494091128 20494091162 gs2317)
    795590532 795559185363172883 795561596590395184 20494595187 20494595223 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
