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

/-- Prime counts and logarithm checkpoints from `991221223` through `991623202`. -/
def gs2792 : List (ℕ × ℕ × ℕ) := [(29788, 20714478348, 20714478353), (30658, 0, 0), (30389, 0, 0),
  (30907, 0, 0), (31280, 0, 0), (31052, 0, 0), (30928, 0, 0), (31187, 0, 0), (29768, 0, 0), (30936,
  0, 0), (31636, 0, 0), (31784, 0, 0), (31666, 0, 0)]

theorem chunk2792 : resEqT (outerT3 2 1 1 10 991221223 991188043969111192 991190719320017834
  20714448284 20714448314 gs2792)
    991623202 991591710053775164 991594386012872246 20714853743 20714853772 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
