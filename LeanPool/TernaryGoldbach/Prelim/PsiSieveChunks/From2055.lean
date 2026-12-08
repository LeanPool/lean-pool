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

/-- Prime counts and logarithm checkpoints from `687743122` through `688150379`. -/
def gs2055 : List (ℕ × ℕ × ℕ) := [(26143, 20348963967, 20348963972), (26251, 0, 0), (26393, 0, 0),
  (25926, 0, 0), (25865, 0, 0), (26108, 0, 0), (25479, 0, 0), (24745, 0, 0), (24766, 0, 0), (24176,
  0, 0), (24338, 0, 0), (25011, 0, 0), (25173, 0, 0), (25397, 0, 0), (26129, 0, 0), (25357, 0, 0)]

theorem chunk2055 : resEqT (outerT3 2 1 1 10 687743122 687716815379525568 687719075524310912
  20348925937 20348925978 gs2055)
    688150379 688123657018403275 688125917903761220 20349517926 20349517966 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
