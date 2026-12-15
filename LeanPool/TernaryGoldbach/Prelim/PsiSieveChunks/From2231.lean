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

/-- Prime counts and logarithm checkpoints from `760239566` through `760641002`. -/
def gs2231 : List (ℕ × ℕ × ℕ) := [(15931, 20449165113, 20449165118), (15726, 0, 0), (15501, 0, 0),
  (16094, 0, 0), (16155, 0, 0), (15624, 0, 0), (15787, 0, 0), (16094, 0, 0), (15624, 0, 0), (15133,
  0, 0), (15972, 0, 0), (16401, 0, 0), (16360, 0, 0), (16503, 0, 0), (15788, 0, 0), (16114, 0, 0),
  (16463, 0, 0), (16483, 0, 0), (16523, 0, 0), (16279, 0, 0), (16442, 0, 0), (16176, 0, 0), (16197,
  0, 0), (16033, 0, 0), (16033, 0, 0)]

theorem chunk2231 : resEqT (outerT3 2 1 1 10 760239566 760200352200035982 760202724729227760
  20449144139 20449144182 gs2231)
    760641002 760602326011301810 760604698956124893 20449672039 20449672081 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
