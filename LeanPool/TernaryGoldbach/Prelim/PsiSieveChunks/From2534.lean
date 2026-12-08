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

/-- Prime counts and logarithm checkpoints from `884932284` through `885332929`. -/
def gs2534 : List (ℕ × ℕ × ℕ) := [(21879, 20601046406, 20601046411), (21714, 0, 0), (21879, 0, 0),
  (21673, 0, 0), (21488, 0, 0), (20993, 0, 0), (20499, 0, 0), (20829, 0, 0), (21302, 0, 0), (21508,
  0, 0), (20891, 0, 0), (20972, 0, 0), (20911, 0, 0), (21138, 0, 0), (21014, 0, 0), (20128, 0, 0),
  (20623, 0, 0), (20540, 0, 0), (20664, 0, 0)]

theorem chunk2534 : resEqT (outerT3 2 1 1 10 884932284 884894667830356208 884897215624157067
  20601021670 20601021699 gs2534)
    885332929 885294414223549003 885296962480127895 20601474307 20601474340 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
