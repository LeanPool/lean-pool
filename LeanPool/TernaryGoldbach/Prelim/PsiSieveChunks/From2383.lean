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

/-- Prime counts and logarithm checkpoints from `822482622` through `822894406`. -/
def gs2383 : List (ℕ × ℕ × ℕ) := [(24424, 20527867605, 20527867610), (24596, 0, 0), (25168, 0, 0),
  (24720, 0, 0), (25116, 0, 0), (25040, 0, 0), (24876, 0, 0), (25356, 0, 0), (24780, 0, 0), (25984,
  0, 0), (27236, 0, 0), (27324, 0, 0), (27166, 0, 0), (26804, 0, 0), (26136, 0, 0), (27058, 0, 0)]

theorem chunk2383 : resEqT (outerT3 2 1 1 10 822482622 822457769457146050 822460222641657076
  20527837897 20527837929 gs2383)
    822894406 822867756110947915 822870209921414437 20528338430 20528338465 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
