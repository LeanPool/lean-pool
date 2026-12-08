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

/-- Prime counts and logarithm checkpoints from `373163106` through `373491167`. -/
def gs1284 : List (ℕ × ℕ × ℕ) := [(7441, 19737546101, 19737546106), (7757, 0, 0), (7975, 0, 0),
  (7579, 0, 0), (7639, 0, 0), (7994, 0, 0), (7975, 0, 0), (8132, 0, 0), (8350, 0, 0), (8231, 0, 0),
  (8250, 0, 0), (8231, 0, 0), (8172, 0, 0), (7916, 0, 0), (7599, 0, 0), (7797, 0, 0), (7422, 0, 0),
  (7461, 0, 0), (7303, 0, 0), (7442, 0, 0), (7639, 0, 0), (7856, 0, 0), (7777, 0, 0), (7758, 0, 0),
  (7915, 0, 0), (8330, 0, 0), (8665, 0, 0), (8567, 0, 0), (8843, 0, 0), (9021, 0, 0), (9238, 0, 0),
  (9376, 0, 0), (9258, 0, 0), (8843, 0, 0), (8705, 0, 0), (8685, 0, 0), (8804, 0, 0), (8804, 0, 0),
  (8744, 0, 0), (8567, 0, 0)]

theorem chunk1284 : resEqT (outerT3 2 1 1 10 373163106 373131912791883589 373133601464608050
  19737526131 19737526193 gs1284)
    373491167 373461418201347392 373463107242973829 19738404881 19738404945 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
