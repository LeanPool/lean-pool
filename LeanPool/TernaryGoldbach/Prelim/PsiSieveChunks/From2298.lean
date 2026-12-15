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

/-- Prime counts and logarithm checkpoints from `787360647` through `787779712`. -/
def gs2298 : List (ℕ × ℕ × ℕ) := [(20690, 20484223232, 20484223237), (20935, 0, 0), (20485, 0, 0),
  (20567, 0, 0), (20321, 0, 0), (20239, 0, 0), (19809, 0, 0), (19543, 0, 0), (19236, 0, 0), (19174,
  0, 0), (19174, 0, 0), (19973, 0, 0), (19707, 0, 0), (20157, 0, 0), (20219, 0, 0), (20424, 0, 0),
  (20076, 0, 0), (19666, 0, 0), (19317, 0, 0), (19666, 0, 0), (19687, 0, 0)]

theorem chunk2298 : resEqT (outerT3 2 1 1 10 787360647 787325217211480301 787327616394191176
  20484196939 20484196973 gs2298)
    787779712 787743018063999625 787745417764191682 20484729037 20484729075 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
