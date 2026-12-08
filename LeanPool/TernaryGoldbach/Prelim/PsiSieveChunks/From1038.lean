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

/-- Prime counts and logarithm checkpoints from `273152923` through `273558936`. -/
def gs1038 : List (ℕ × ℕ × ℕ) := [(12044, 19425586443, 19425586448), (12375, 0, 0), (12200, 0, 0),
  (11850, 0, 0), (11132, 0, 0), (10996, 0, 0), (11306, 0, 0), (10937, 0, 0), (11365, 0, 0), (11093,
  0, 0), (11481, 0, 0), (11443, 0, 0), (11248, 0, 0), (11152, 0, 0), (11073, 0, 0), (11404, 0, 0),
  (11520, 0, 0), (12045, 0, 0), (11579, 0, 0), (11734, 0, 0), (11968, 0, 0), (12220, 0, 0), (12356,
  0, 0), (12258, 0, 0), (12589, 0, 0), (12784, 0, 0), (12783, 0, 0), (12881, 0, 0), (12706, 0, 0),
  (12259, 0, 0), (12861, 0, 0), (13095, 0, 0), (13075, 0, 0), (12201, 0, 0)]

theorem chunk1038 : resEqT (outerT3 2 1 1 10 273152923 273131912940440422 273133366503425401
  19425542305 19425542408 gs1038)
    273558936 273538446376913348 273539900857592442 19427027593 19427027694 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
