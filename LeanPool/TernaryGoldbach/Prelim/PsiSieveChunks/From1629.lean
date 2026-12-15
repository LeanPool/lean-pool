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

/-- Prime counts and logarithm checkpoints from `514117362` through `514482679`. -/
def gs1629 : List (ℕ × ℕ × ℕ) := [(9447, 20057980501, 20057980506), (9829, 0, 0), (9508, 0, 0),
  (9347, 0, 0), (9348, 0, 0), (9087, 0, 0), (9026, 0, 0), (9368, 0, 0), (9407, 0, 0), (9488, 0, 0),
  (9388, 0, 0), (9347, 0, 0), (9368, 0, 0), (9408, 0, 0), (9026, 0, 0), (9067, 0, 0), (9668, 0, 0),
  (9388, 0, 0), (9388, 0, 0), (9468, 0, 0), (9247, 0, 0), (8726, 0, 0), (8725, 0, 0), (8907, 0, 0),
  (9107, 0, 0), (9066, 0, 0), (9569, 0, 0), (9267, 0, 0), (9268, 0, 0), (9046, 0, 0), (8947, 0, 0),
  (8686, 0, 0), (8745, 0, 0), (8847, 0, 0), (8906, 0, 0), (8505, 0, 0), (8365, 0, 0), (8505, 0, 0),
  (8987, 0, 0), (8525, 0, 0)]

theorem chunk1629 : resEqT (outerT3 2 1 1 10 514117362 514081461411818504 514083442243414022
  20057962101 20057962156 gs1629)
    514482679 514446161575949413 514448142731315906 20058672419 20058672476 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
